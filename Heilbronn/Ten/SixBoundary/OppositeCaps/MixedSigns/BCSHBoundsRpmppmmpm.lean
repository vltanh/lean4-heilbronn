module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppm

/-! The scalar contradiction of the BC/SH route BoundsRpmppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmpm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((7377121/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((82631241/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((92092724946853/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12107/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((205973251101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((130551073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (71380169/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((71380169/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (1,[56, 239]), (-1,[26, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (0,9,5,4,8) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 9 5 4 8 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 52, 48], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [68, 56, 67, 57, 10], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [79, 38, 68, 53, 7], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 3, [0, 47, 69, 48, 23], ⟨389, true, (3229/31250)⟩⟩, ⟨.polynomial 4, [74, 45, 2, 47, 22], ⟨356, true, (15749/100000)⟩⟩, ⟨.polynomial 5, [3, 44, 71, 46, 23], ⟨369, true, (28287/200000)⟩⟩, ⟨.polynomial 6, [52, 43, 51, 47, 5], ⟨138, true, (104071/1000000)⟩⟩, ⟨.polynomial 7, [71, 32, 60, 41, 19], ⟨489, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (103239/1000000)⟩, ⟨138, true, (104071/1000000)⟩, ⟨369, true, (28287/200000)⟩, ⟨356, true, (15749/100000)⟩, ⟨389, true, (3229/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 41, 68, 52, 22], ⟨359, true, (148171/1000000)⟩⟩, ⟨.polynomial 9, [75, 30, 63, 3, 19], ⟨379, true, (137031/1000000)⟩⟩, ⟨.polynomial 10, [65, 6, 63, 4, 27], ⟨689, true, (37823/250000)⟩⟩, ⟨.polynomial 11, [71, 3, 64, 44, 25], ⟨589, true, (55607/500000)⟩⟩, ⟨.polynomial 12, [66, 1, 65, 33, 22], ⟨789, true, (17331/125000)⟩⟩, ⟨.polynomial 13, [60, 72, 48, 81, 59, 75, 16], ⟨47, true, (9883/100000)⟩⟩, ⟨.polynomial 14, [60, 70, 46, 11, 55, 78, 25], ⟨346, true, (62249/500000)⟩⟩, ⟨.polynomial 15, [56, 68, 38, 12, 54, 71, 26], ⟨369, true, (39047/250000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (39047/250000)⟩, ⟨346, true, (62249/500000)⟩, ⟨47, true, (9883/100000)⟩, ⟨789, true, (17331/125000)⟩, ⟨589, true, (55607/500000)⟩, ⟨689, true, (37823/250000)⟩, ⟨379, true, (137031/1000000)⟩, ⟨359, true, (148171/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 64, 11, 92, 14, 66, 24], ⟨56, true, (5567/40000)⟩⟩, ⟨.polynomial 17, [86, 65, 58, 93, 15, 66, 25], ⟨16, true, (1703/12500)⟩⟩, ⟨.polynomial 18, [65, 91, 83, 70, 88, 66, 38], ⟨256, true, (46529/500000)⟩⟩, ⟨.polynomial 19, [63, 92, 82, 71, 85, 67, 39], ⟨269, true, (133639/1000000)⟩⟩, ⟨.polynomial 20, [96, 61, 68, 89, 93, 66, 26], ⟨46, true, (123591/1000000)⟩⟩, ⟨.polynomial 21, [0, 14, 77, 67, 85, 62, 39], ⟨468, true, (120439/1000000)⟩⟩, ⟨.polynomial 22, [5, 15, 78, 65, 83, 63, 40], ⟨568, true, (16987/125000)⟩⟩, ⟨.polynomial 23, [99, 7, 71, 89, 96, 67, 28], ⟨46, true, (36381/250000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (36381/250000)⟩, ⟨568, true, (16987/125000)⟩, ⟨468, true, (120439/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨269, true, (133639/1000000)⟩, ⟨256, true, (46529/500000)⟩, ⟨16, true, (1703/12500)⟩, ⟨56, true, (5567/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 8, 5, 90, 97, 15, 29], ⟨56, true, (140091/1000000)⟩⟩, ⟨.polynomial 25, [100, 56, 87, 74, 97, 60, 41], ⟨257, true, (95357/1000000)⟩⟩, ⟨.polynomial 26, [23, 47, 22, 83, 79, 64, 43], ⟨678, true, (24779/250000)⟩⟩, ⟨.polynomial 27, [73, 48, 57, 65, 71, 51, 29], ⟨467, true, (100391/1000000)⟩⟩, ⟨.polynomial 28, [26, 10, 69], ⟨13, true, (332479/1000000)⟩⟩, ⟨.polynomial 29, [27, 86, 67], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 30, [47, 84, 20], ⟨37, false, (609299/1000000)⟩⟩, ⟨.polynomial 31, [17, 90, 62], ⟨14, true, (28483/100000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (28483/100000)⟩, ⟨37, false, (609299/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (332479/1000000)⟩, ⟨467, true, (100391/1000000)⟩, ⟨678, true, (24779/250000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨56, true, (140091/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 88, 10], ⟨48, true, (358963/1000000)⟩⟩, ⟨.polynomial 33, [8, 89, 10], ⟨58, true, (368987/1000000)⟩⟩, ⟨.polynomial 34, [86, 14, 18], ⟨239, true, (382827/1000000)⟩⟩, ⟨.polynomial 35, [66, 7, 59], ⟨146, true, (286391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [54, 77, 18, 34, 101, 83, 71], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [55, 78, 19, 35, 3, 79, 64], ⟨568, true, (155837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [7, 76, 95, 36, 91, 34, 25], ⟨689, true, (199469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [56, 23, 94, 37, 6, 84, 31], ⟨468, true, (143751/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (143751/1000000)⟩, ⟨689, true, (199469/1000000)⟩, ⟨568, true, (155837/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨146, true, (286391/1000000)⟩, ⟨239, true, (382827/1000000)⟩, ⟨58, true, (368987/1000000)⟩, ⟨48, true, (358963/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (143751/1000000)⟩, ⟨689, true, (199469/1000000)⟩, ⟨568, true, (155837/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨146, true, (286391/1000000)⟩, ⟨239, true, (382827/1000000)⟩, ⟨14, true, (28483/100000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (332479/1000000)⟩, ⟨678, true, (24779/250000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨46, true, (36381/250000)⟩, ⟨369, true, (39047/250000)⟩, ⟨346, true, (62249/500000)⟩, ⟨47, true, (9883/100000)⟩, ⟨589, true, (55607/500000)⟩, ⟨359, true, (148171/1000000)⟩, ⟨356, true, (15749/100000)⟩, ⟨389, true, (3229/31250)⟩, ⟨38, true, (243/2500)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 8, 10, 11, 13, 14, 16, 24, 25, 26, 28, 31, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 73, 74, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 105, 106, 110, 111, 112, 113, 114, 115, 116, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [36, 48, 70, 14, 71, 49, 45], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 47, 71, 73, 12, 4, 5], ⟨467, true, (154637/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [32, 43, 67, 70, 77, 19, 18], ⟨357, true, (106137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 44, 68, 71, 77, 15], ⟨379, true, (139451/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 45, 69, 72, 77, 7, 53], ⟨457, true, (56197/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [34, 6, 71, 72, 24, 79], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 7, 72, 73, 88, 69, 11], ⟨236, true, (123751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [36, 8, 73, 74, 40, 28, 52], ⟨156, false, (69093/100000)⟩⟩]
def state5 : List Endpoint := [⟨156, false, (69093/100000)⟩, ⟨236, true, (123751/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨457, true, (56197/500000)⟩, ⟨379, true, (139451/1000000)⟩, ⟨357, true, (106137/500000)⟩, ⟨467, true, (154637/1000000)⟩, ⟨579, true, (28993/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 21, 69, 1, 88, 83, 81], ⟨56, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 22, 70, 2, 88, 17, 15], ⟨16, true, (81357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 23, 71, 3, 87, 17, 24], ⟨67, true, (24349/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [39, 24, 72, 4, 38, 71], ⟨356, false, (482537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 25, 73, 5, 22, 9, 7], ⟨567, true, (57513/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 57, 0, 59, 93, 92, 91], ⟨27, true, (51929/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [34, 55, 56, 58, 70, 31, 30], ⟨357, true, (8629/40000)⟩⟩, ⟨.polynomial 36, [79, 50], ⟨49, true, (289059/1000000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (289059/1000000)⟩, ⟨357, true, (8629/40000)⟩, ⟨27, true, (51929/500000)⟩, ⟨567, true, (57513/500000)⟩, ⟨356, false, (482537/1000000)⟩, ⟨67, true, (24349/200000)⟩, ⟨16, true, (81357/500000)⟩, ⟨56, true, (111917/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [25, 57], ⟨89, true, (349483/500000)⟩⟩, ⟨.polynomial 38, [11, 7, 71], ⟨13, true, (36029/100000)⟩⟩, ⟨.polynomial 39, [55, 83, 14], ⟨37, false, (606879/1000000)⟩⟩, ⟨.polynomial 40, [30, 86, 19], ⟨48, true, (15291/40000)⟩⟩, ⟨.polynomial 41, [11, 87, 22], ⟨58, true, (472671/1000000)⟩⟩, ⟨.polynomial 42, [93, 86, 20], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 43, [11, 87, 63], ⟨69, true, (61549/200000)⟩⟩, ⟨.polynomial 44, [76, 19, 65], ⟨139, true, (325451/1000000)⟩⟩]
def state7 : List Endpoint := [⟨139, true, (325451/1000000)⟩, ⟨69, true, (61549/200000)⟩, ⟨59, true, (75493/250000)⟩, ⟨58, true, (472671/1000000)⟩, ⟨48, true, (15291/40000)⟩, ⟨37, false, (606879/1000000)⟩, ⟨13, true, (36029/100000)⟩, ⟨89, true, (349483/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [72, 22, 68], ⟨146, true, (340637/1000000)⟩⟩, ⟨.polynomial 46, [71, 12, 69], ⟨156, true, (150513/500000)⟩⟩, ⟨.polynomial 1, [45, 3, 100, 93, 55], ⟨36, true, (26941/250000)⟩⟩, ⟨.polynomial 2, [109, 45, 101, 90, 52], ⟨38, true, (24619/250000)⟩⟩, ⟨.polynomial 3, [0, 85, 102, 86, 68], ⟨389, true, (103659/1000000)⟩⟩, ⟨.polynomial 47, [85, 80, 84, 83, 17], ⟨138, true, (15001/125000)⟩⟩, ⟨.polynomial 7, [10, 45, 13, 80, 62], ⟨489, true, (30667/250000)⟩⟩, ⟨.polynomial 8, [105, 80, 9, 88, 65], ⟨359, true, (3851/25000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (3851/25000)⟩, ⟨489, true, (30667/250000)⟩, ⟨138, true, (15001/125000)⟩, ⟨389, true, (103659/1000000)⟩, ⟨38, true, (24619/250000)⟩, ⟨36, true, (26941/250000)⟩, ⟨156, true, (150513/500000)⟩, ⟨146, true, (340637/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [10, 1, 15, 81, 66], ⟨589, true, (6079/50000)⟩⟩, ⟨.polynomial 12, [98, 34, 16, 74, 63], ⟨789, true, (36841/250000)⟩⟩, ⟨.polynomial 14, [93, 101, 9, 6, 88, 14, 65], ⟨346, true, (145787/1000000)⟩⟩, ⟨.polynomial 48, [91, 102, 9, 7, 89, 14, 66], ⟨356, true, (32633/200000)⟩⟩, ⟨.polynomial 15, [90, 19, 79, 8, 12, 103, 67], ⟨369, true, (163011/1000000)⟩⟩, ⟨.polynomial 49, [91, 20, 88, 106, 7, 14, 74], ⟨168, true, (131753/1000000)⟩⟩, ⟨.polynomial 19, [95, 116, 22, 31, 112, 99, 78], ⟨269, true, (18191/125000)⟩⟩, ⟨.polynomial 50, [112, 92, 34, 21, 111, 98, 62], ⟨47, true, (111039/1000000)⟩⟩]
def state9 : List Endpoint := [⟨47, true, (111039/1000000)⟩, ⟨269, true, (18191/125000)⟩, ⟨168, true, (131753/1000000)⟩, ⟨369, true, (163011/1000000)⟩, ⟨356, true, (32633/200000)⟩, ⟨346, true, (145787/1000000)⟩, ⟨789, true, (36841/250000)⟩, ⟨589, true, (6079/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨47, true, (111039/1000000)⟩, ⟨269, true, (18191/125000)⟩, ⟨168, true, (131753/1000000)⟩, ⟨369, true, (163011/1000000)⟩, ⟨356, true, (32633/200000)⟩, ⟨346, true, (145787/1000000)⟩, ⟨789, true, (36841/250000)⟩, ⟨589, true, (6079/50000)⟩, ⟨359, true, (3851/25000)⟩, ⟨489, true, (30667/250000)⟩, ⟨138, true, (15001/125000)⟩, ⟨389, true, (103659/1000000)⟩, ⟨38, true, (24619/250000)⟩, ⟨36, true, (26941/250000)⟩, ⟨146, true, (340637/1000000)⟩, ⟨69, true, (61549/200000)⟩, ⟨59, true, (75493/250000)⟩, ⟨58, true, (472671/1000000)⟩, ⟨37, false, (606879/1000000)⟩, ⟨89, true, (349483/500000)⟩, ⟨357, true, (8629/40000)⟩, ⟨27, true, (51929/500000)⟩, ⟨67, true, (24349/200000)⟩, ⟨16, true, (81357/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨236, true, (123751/1000000)⟩, ⟨457, true, (56197/500000)⟩, ⟨468, true, (143751/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1778931/3137500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 26, 29, 30, 31, 33, 35, 40, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [24, 10, 74, 65, 17, 63, 47], ⟨568, true, (181941/1000000)⟩⟩, ⟨.polynomial 23, [86, 4, 71, 80, 83, 67, 35], ⟨46, true, (146979/1000000)⟩⟩, ⟨.polynomial 26, [14, 52, 13, 24, 21, 63, 48], ⟨678, true, (51697/500000)⟩⟩, ⟨.polynomial 28, [16, 26, 66], ⟨13, true, (181739/500000)⟩⟩, ⟨.polynomial 29, [17, 26, 65], ⟨37, true, (322509/1000000)⟩⟩, ⟨.polynomial 31, [5, 81, 62], ⟨14, true, (297039/1000000)⟩⟩, ⟨.polynomial 32, [4, 80, 33], ⟨48, true, (38373/100000)⟩⟩, ⟨.polynomial 51, [7, 80, 63], ⟨49, true, (297039/1000000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (297039/1000000)⟩, ⟨48, true, (38373/100000)⟩, ⟨14, true, (297039/1000000)⟩, ⟨37, true, (322509/1000000)⟩, ⟨13, true, (181739/500000)⟩, ⟨678, true, (51697/500000)⟩, ⟨46, true, (146979/1000000)⟩, ⟨568, true, (181941/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 33, [32, 82, 7], ⟨58, true, (19951/40000)⟩⟩, ⟨.polynomial 34, [34, 10, 12], ⟨239, true, (43229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [59, 15, 8, 23, 87, 30, 36], ⟨567, true, (58679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [29, 72, 33, 24, 30, 22, 17], ⟨689, true, (101323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [58, 15, 27, 25, 5, 79, 21], ⟨468, true, (153273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 70, 89, 13, 29, 71, 67], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 69, 90, 91, 12, 42, 28], ⟨467, true, (32497/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [54, 65, 88, 37, 94, 18], ⟨379, true, (14057/100000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (14057/100000)⟩, ⟨467, true, (32497/200000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (153273/1000000)⟩, ⟨689, true, (101323/500000)⟩, ⟨567, true, (58679/500000)⟩, ⟨239, true, (43229/100000)⟩, ⟨58, true, (19951/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [54, 4, 31, 90, 28, 95], ⟨36, true, (27053/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 5, 32, 91, 103, 89, 7], ⟨236, true, (129/1000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [56, 6, 33, 92, 60, 48, 72], ⟨156, false, (86291/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 24, 89, 1, 102, 15, 13], ⟨16, true, (85497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 25, 90, 2, 41, 15, 20], ⟨67, true, (136071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [58, 26, 91, 3, 57, 90], ⟨356, false, (475567/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 75, 11, 77, 106, 105, 104], ⟨27, true, (103867/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [52, 73, 74, 76, 88, 27, 31], ⟨357, true, (110273/500000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (110273/500000)⟩, ⟨27, true, (103867/1000000)⟩, ⟨356, false, (475567/1000000)⟩, ⟨67, true, (136071/1000000)⟩, ⟨16, true, (85497/500000)⟩, ⟨156, false, (86291/125000)⟩, ⟨236, true, (129/1000)⟩, ⟨36, true, (27053/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (110273/500000)⟩, ⟨27, true, (103867/1000000)⟩, ⟨356, false, (475567/1000000)⟩, ⟨67, true, (136071/1000000)⟩, ⟨16, true, (85497/500000)⟩, ⟨236, true, (129/1000)⟩, ⟨36, true, (27053/250000)⟩, ⟨379, true, (14057/100000)⟩, ⟨467, true, (32497/200000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨468, true, (153273/1000000)⟩, ⟨567, true, (58679/500000)⟩, ⟨58, true, (19951/40000)⟩, ⟨49, true, (297039/1000000)⟩, ⟨678, true, (51697/500000)⟩, ⟨46, true, (146979/1000000)⟩, ⟨168, true, (131753/1000000)⟩, ⟨346, true, (145787/1000000)⟩, ⟨589, true, (6079/50000)⟩, ⟨389, true, (103659/1000000)⟩, ⟨38, true, (24619/250000)⟩, ⟨56, true, (111917/500000)⟩, ⟨457, true, (56197/500000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 21, 22, 26, 29, 31, 35, 36, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [14, 43], ⟨89, true, (175811/250000)⟩⟩, ⟨.polynomial 52, [7, 16, 18], ⟨34, true, (200489/500000)⟩⟩, ⟨.polynomial 38, [8, 6, 57], ⟨13, true, (186103/500000)⟩⟩, ⟨.polynomial 40, [18, 69, 13], ⟨48, true, (98313/250000)⟩⟩, ⟨.polynomial 42, [73, 69, 13], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 53, [9, 71, 21], ⟨18, true, (395747/1000000)⟩⟩, ⟨.polynomial 43, [9, 71, 49], ⟨69, true, (322071/1000000)⟩⟩, ⟨.polynomial 44, [61, 14, 51], ⟨139, true, (32657/100000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (32657/100000)⟩, ⟨69, true, (322071/1000000)⟩, ⟨18, true, (395747/1000000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨48, true, (98313/250000)⟩, ⟨13, true, (186103/500000)⟩, ⟨34, true, (200489/500000)⟩, ⟨89, true, (175811/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 45, [57, 16, 54], ⟨146, true, (69697/200000)⟩⟩, ⟨.polynomial 46, [57, 20, 55], ⟨156, true, (151679/500000)⟩⟩, ⟨.polynomial 1, [30, 3, 81, 76, 42], ⟨36, true, (109821/1000000)⟩⟩, ⟨.polynomial 2, [89, 30, 82, 75, 39], ⟨38, true, (98517/1000000)⟩⟩, ⟨.polynomial 3, [0, 70, 83, 71, 54], ⟨389, true, (10367/100000)⟩⟩, ⟨.polynomial 47, [70, 65, 69, 68, 15], ⟨138, true, (121767/1000000)⟩⟩, ⟨.polynomial 7, [10, 32, 13, 65, 48], ⟨489, true, (64583/500000)⟩⟩, ⟨.polynomial 8, [86, 65, 10, 73, 51], ⟨359, true, (30953/200000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (30953/200000)⟩, ⟨489, true, (64583/500000)⟩, ⟨138, true, (121767/1000000)⟩, ⟨389, true, (10367/100000)⟩, ⟨38, true, (98517/1000000)⟩, ⟨36, true, (109821/1000000)⟩, ⟨156, true, (151679/500000)⟩, ⟨146, true, (69697/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [11, 1, 15, 66, 52], ⟨589, true, (31207/250000)⟩⟩, ⟨.polynomial 54, [80, 83, 8, 90, 79, 11, 54], ⟨126, true, (37643/250000)⟩⟩, ⟨.polynomial 14, [78, 84, 9, 6, 73, 14, 51], ⟨346, true, (37047/250000)⟩⟩, ⟨.polynomial 48, [76, 85, 9, 7, 74, 31, 52], ⟨356, true, (166711/1000000)⟩⟩, ⟨.polynomial 15, [75, 19, 65, 8, 12, 86, 53], ⟨369, true, (163693/1000000)⟩⟩, ⟨.polynomial 49, [76, 20, 73, 88, 7, 14, 60], ⟨168, true, (2699/20000)⟩⟩, ⟨.polynomial 19, [80, 96, 35, 27, 93, 84, 64], ⟨269, true, (14861/100000)⟩⟩, ⟨.polynomial 50, [93, 77, 45, 20, 92, 83, 49], ⟨47, true, (112567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (112567/1000000)⟩, ⟨269, true, (14861/100000)⟩, ⟨168, true, (2699/20000)⟩, ⟨369, true, (163693/1000000)⟩, ⟨356, true, (166711/1000000)⟩, ⟨346, true, (37047/250000)⟩, ⟨126, true, (37643/250000)⟩, ⟨589, true, (31207/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [45, 10, 90, 81, 36, 79, 64], ⟨568, true, (23277/125000)⟩⟩, ⟨.polynomial 55, [91, 17, 24, 80, 18, 11, 65], ⟨689, true, (102267/500000)⟩⟩, ⟨.polynomial 23, [103, 5, 88, 97, 100, 84, 54], ⟨46, true, (1177/8000)⟩⟩, ⟨.polynomial 26, [15, 70, 14, 30, 26, 80, 66], ⟨678, true, (26411/250000)⟩⟩, ⟨.polynomial 56, [26, 37, 89, 93, 98, 35, 69], ⟨479, true, (95309/1000000)⟩⟩, ⟨.polynomial 28, [18, 33, 84], ⟨13, true, (74763/200000)⟩⟩, ⟨.polynomial 29, [19, 33, 83], ⟨37, true, (84723/250000)⟩⟩, ⟨.polynomial 57, [20, 70, 10], ⟨69, false, (70727/125000)⟩⟩]
def state16 : List Endpoint := [⟨69, false, (70727/125000)⟩, ⟨37, true, (84723/250000)⟩, ⟨13, true, (74763/200000)⟩, ⟨479, true, (95309/1000000)⟩, ⟨678, true, (26411/250000)⟩, ⟨46, true, (1177/8000)⟩, ⟨689, true, (102267/500000)⟩, ⟨568, true, (23277/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [8, 100, 81], ⟨14, true, (298567/1000000)⟩⟩, ⟨.polynomial 32, [6, 99, 43], ⟨48, true, (196699/500000)⟩⟩, ⟨.polynomial 51, [10, 99, 5], ⟨49, true, (75219/250000)⟩⟩, ⟨.polynomial 33, [56, 101, 10], ⟨58, true, (10061/20000)⟩⟩, ⟨.polynomial 34, [41, 13, 15], ⟨239, true, (441303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 18, 10, 26, 106, 37, 59], ⟨567, true, (59143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 17, 31, 27, 4, 97, 23], ⟨468, true, (78159/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [77, 88, 107, 15, 34, 89, 86], ⟨579, true, (2979/25000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (2979/25000)⟩, ⟨468, true, (78159/500000)⟩, ⟨567, true, (59143/500000)⟩, ⟨239, true, (441303/1000000)⟩, ⟨58, true, (10061/20000)⟩, ⟨49, true, (75219/250000)⟩, ⟨48, true, (196699/500000)⟩, ⟨14, true, (298567/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (2979/25000)⟩, ⟨468, true, (78159/500000)⟩, ⟨567, true, (59143/500000)⟩, ⟨239, true, (441303/1000000)⟩, ⟨58, true, (10061/20000)⟩, ⟨49, true, (75219/250000)⟩, ⟨14, true, (298567/1000000)⟩, ⟨69, false, (70727/125000)⟩, ⟨37, true, (84723/250000)⟩, ⟨13, true, (74763/200000)⟩, ⟨678, true, (26411/250000)⟩, ⟨46, true, (1177/8000)⟩, ⟨689, true, (102267/500000)⟩, ⟨47, true, (112567/1000000)⟩, ⟨168, true, (2699/20000)⟩, ⟨369, true, (163693/1000000)⟩, ⟨356, true, (166711/1000000)⟩, ⟨346, true, (37047/250000)⟩, ⟨126, true, (37643/250000)⟩, ⟨589, true, (31207/250000)⟩, ⟨359, true, (30953/200000)⟩, ⟨489, true, (64583/500000)⟩, ⟨389, true, (10367/100000)⟩, ⟨38, true, (98517/1000000)⟩, ⟨146, true, (69697/200000)⟩, ⟨69, true, (322071/1000000)⟩, ⟨27, true, (103867/1000000)⟩, ⟨67, true, (136071/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 33, 41, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 53, 73, 74, 11, 28, 24], ⟨467, true, (40903/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [8, 49, 71, 28, 77, 16], ⟨379, true, (70487/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 50, 72, 29, 77, 30, 57], ⟨457, true, (22487/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [40, 15, 28, 74, 26, 79], ⟨36, true, (27459/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [41, 16, 29, 75, 87, 73, 7], ⟨236, true, (32489/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [42, 17, 30, 76, 45, 34, 57], ⟨156, false, (689969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 23, 73, 1, 86, 15, 12], ⟨16, true, (173047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 24, 74, 2, 33, 15, 20], ⟨67, true, (138697/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (138697/1000000)⟩, ⟨16, true, (173047/1000000)⟩, ⟨156, false, (689969/1000000)⟩, ⟨236, true, (32489/250000)⟩, ⟨36, true, (27459/250000)⟩, ⟨457, true, (22487/200000)⟩, ⟨379, true, (70487/500000)⟩, ⟨467, true, (40903/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [44, 25, 75, 3, 43, 74], ⟨356, false, (474297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [43, 69, 27, 4, 41, 39], ⟨169, false, (134263/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 61, 12, 63, 91, 90, 89], ⟨27, true, (103873/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [1, 59, 60, 62, 73, 27, 31], ⟨357, true, (44351/200000)⟩⟩, ⟨.polynomial 37, [22, 60], ⟨89, true, (352747/500000)⟩⟩, ⟨.polynomial 52, [9, 24, 30], ⟨34, true, (405149/1000000)⟩⟩, ⟨.polynomial 38, [10, 7, 74], ⟨13, true, (375883/1000000)⟩⟩, ⟨.polynomial 58, [59, 11, 30], ⟨69, false, (565801/1000000)⟩⟩]
def state19 : List Endpoint := [⟨69, false, (565801/1000000)⟩, ⟨13, true, (375883/1000000)⟩, ⟨34, true, (405149/1000000)⟩, ⟨89, true, (352747/500000)⟩, ⟨357, true, (44351/200000)⟩, ⟨27, true, (103873/1000000)⟩, ⟨169, false, (134263/250000)⟩, ⟨356, false, (474297/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [27, 87, 17], ⟨48, true, (396443/1000000)⟩⟩, ⟨.polynomial 42, [91, 87, 17], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 53, [11, 89, 32], ⟨18, true, (400997/1000000)⟩⟩, ⟨.polynomial 43, [11, 89, 67], ⟨69, true, (324697/1000000)⟩⟩, ⟨.polynomial 44, [79, 18, 69], ⟨139, true, (163487/500000)⟩⟩, ⟨.polynomial 45, [75, 20, 72], ⟨146, true, (87403/250000)⟩⟩, ⟨.polynomial 46, [75, 24, 73], ⟨156, true, (152143/500000)⟩⟩, ⟨.polynomial 1, [46, 3, 99, 94, 60], ⟨36, true, (27533/250000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (27533/250000)⟩, ⟨156, true, (152143/500000)⟩, ⟨146, true, (87403/250000)⟩, ⟨139, true, (163487/500000)⟩, ⟨69, true, (324697/1000000)⟩, ⟨18, true, (400997/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (396443/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [107, 46, 100, 93, 57], ⟨38, true, (49259/500000)⟩⟩, ⟨.polynomial 47, [87, 82, 86, 85, 16], ⟨138, true, (122093/1000000)⟩⟩, ⟨.polynomial 59, [1, 47, 13, 90, 68], ⟨389, true, (104033/1000000)⟩⟩, ⟨.polynomial 7, [10, 46, 14, 83, 66], ⟨489, true, (32829/250000)⟩⟩, ⟨.polynomial 8, [104, 83, 10, 91, 69], ⟨359, true, (77427/500000)⟩⟩, ⟨.polynomial 9, [105, 77, 99, 44, 13], ⟨379, true, (140977/1000000)⟩⟩, ⟨.polynomial 11, [12, 2, 17, 85, 71], ⟨589, true, (125913/1000000)⟩⟩, ⟨.polynomial 54, [99, 102, 9, 109, 98, 12, 73], ⟨126, true, (151359/1000000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (151359/1000000)⟩, ⟨589, true, (125913/1000000)⟩, ⟨379, true, (140977/1000000)⟩, ⟨359, true, (77427/500000)⟩, ⟨489, true, (32829/250000)⟩, ⟨389, true, (104033/1000000)⟩, ⟨138, true, (122093/1000000)⟩, ⟨38, true, (49259/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨126, true, (151359/1000000)⟩, ⟨589, true, (125913/1000000)⟩, ⟨379, true, (140977/1000000)⟩, ⟨359, true, (77427/500000)⟩, ⟨489, true, (32829/250000)⟩, ⟨389, true, (104033/1000000)⟩, ⟨138, true, (122093/1000000)⟩, ⟨38, true, (49259/500000)⟩, ⟨36, true, (27533/250000)⟩, ⟨156, true, (152143/500000)⟩, ⟨146, true, (87403/250000)⟩, ⟨139, true, (163487/500000)⟩, ⟨69, true, (324697/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨48, true, (396443/1000000)⟩, ⟨13, true, (375883/1000000)⟩, ⟨34, true, (405149/1000000)⟩, ⟨89, true, (352747/500000)⟩, ⟨357, true, (44351/200000)⟩, ⟨27, true, (103873/1000000)⟩, ⟨67, true, (138697/1000000)⟩, ⟨16, true, (173047/1000000)⟩, ⟨236, true, (32489/250000)⟩, ⟨457, true, (22487/200000)⟩, ⟨579, true, (2979/25000)⟩, ⟨468, true, (78159/500000)⟩, ⟨58, true, (10061/20000)⟩, ⟨49, true, (75219/250000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 24, 25, 27, 29, 32, 33, 36, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 14, [65, 71, 10, 7, 60, 14, 38], ⟨346, true, (14873/100000)⟩⟩, ⟨.polynomial 48, [63, 72, 10, 8, 61, 27, 39], ⟨356, true, (523/3125)⟩⟩, ⟨.polynomial 15, [62, 19, 52, 9, 13, 73, 40], ⟨369, true, (164021/1000000)⟩⟩, ⟨.polynomial 19, [66, 82, 30, 25, 79, 70, 50], ⟨269, true, (149557/1000000)⟩⟩, ⟨.polynomial 50, [79, 63, 27, 19, 78, 69, 35], ⟨47, true, (3533/31250)⟩⟩, ⟨.polynomial 55, [76, 16, 22, 65, 17, 11, 50], ⟨689, true, (12847/62500)⟩⟩, ⟨.polynomial 23, [88, 3, 73, 82, 85, 69, 39], ⟨46, true, (29439/200000)⟩⟩, ⟨.polynomial 26, [14, 55, 12, 27, 24, 65, 51], ⟨678, true, (106277/1000000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (106277/1000000)⟩, ⟨46, true, (29439/200000)⟩, ⟨689, true, (12847/62500)⟩, ⟨47, true, (3533/31250)⟩, ⟨269, true, (149557/1000000)⟩, ⟨369, true, (164021/1000000)⟩, ⟨356, true, (523/3125)⟩, ⟨346, true, (14873/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 56, [24, 32, 74, 78, 83, 10, 54], ⟨479, true, (48059/500000)⟩⟩, ⟨.polynomial 60, [17, 2, 8], ⟨34, true, (406057/1000000)⟩⟩, ⟨.polynomial 28, [18, 31, 70], ⟨13, true, (376179/1000000)⟩⟩, ⟨.polynomial 29, [19, 31, 69], ⟨37, true, (341829/1000000)⟩⟩, ⟨.polynomial 57, [20, 56, 9], ⟨69, false, (565177/1000000)⟩⟩, ⟨.polynomial 31, [8, 86, 67], ⟨14, true, (18691/62500)⟩⟩, ⟨.polynomial 32, [7, 85, 39], ⟨48, true, (396513/1000000)⟩⟩, ⟨.polynomial 51, [10, 85, 6], ⟨49, true, (151087/500000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (151087/500000)⟩, ⟨48, true, (396513/1000000)⟩, ⟨14, true, (18691/62500)⟩, ⟨69, false, (565177/1000000)⟩, ⟨37, true, (341829/1000000)⟩, ⟨13, true, (376179/1000000)⟩, ⟨34, true, (406057/1000000)⟩, ⟨479, true, (48059/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [38, 12, 13], ⟨239, true, (221767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 16, 10, 25, 91, 35, 40], ⟨567, true, (4741/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [62, 15, 30, 26, 3, 82, 22], ⟨468, true, (157339/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [62, 73, 92, 14, 32, 74, 71], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 73, 93, 94, 13, 48, 30], ⟨467, true, (163781/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [8, 69, 91, 41, 97, 18], ⟨379, true, (141187/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 70, 92, 42, 97, 50, 77], ⟨457, true, (112457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 17, 35, 94, 106, 92, 6], ⟨236, true, (130193/1000000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (130193/1000000)⟩, ⟨457, true, (112457/1000000)⟩, ⟨379, true, (141187/1000000)⟩, ⟨467, true, (163781/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨468, true, (157339/1000000)⟩, ⟨567, true, (4741/40000)⟩, ⟨239, true, (221767/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [61, 18, 36, 95, 64, 53, 76], ⟨156, false, (43111/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 24, 92, 1, 105, 14, 11], ⟨16, true, (3471/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 25, 93, 2, 45, 14, 21], ⟨67, true, (27843/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [63, 26, 94, 3, 62, 93], ⟨356, false, (236991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [62, 88, 28, 4, 60, 58], ⟨169, false, (134201/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 80, 11, 82, 110, 109, 108], ⟨27, true, (25969/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [1, 78, 79, 81, 92, 28, 33], ⟨357, true, (55489/250000)⟩⟩, ⟨.polynomial 37, [23, 79], ⟨89, true, (706127/1000000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (706127/1000000)⟩, ⟨357, true, (55489/250000)⟩, ⟨27, true, (25969/250000)⟩, ⟨169, false, (134201/250000)⟩, ⟨356, false, (236991/500000)⟩, ⟨67, true, (27843/200000)⟩, ⟨16, true, (3471/20000)⟩, ⟨156, false, (43111/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨89, true, (706127/1000000)⟩, ⟨357, true, (55489/250000)⟩, ⟨27, true, (25969/250000)⟩, ⟨356, false, (236991/500000)⟩, ⟨67, true, (27843/200000)⟩, ⟨16, true, (3471/20000)⟩, ⟨236, true, (130193/1000000)⟩, ⟨457, true, (112457/1000000)⟩, ⟨379, true, (141187/1000000)⟩, ⟨467, true, (163781/1000000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨468, true, (157339/1000000)⟩, ⟨49, true, (151087/500000)⟩, ⟨34, true, (406057/1000000)⟩, ⟨46, true, (29439/200000)⟩, ⟨589, true, (125913/1000000)⟩, ⟨489, true, (32829/250000)⟩, ⟨389, true, (104033/1000000)⟩, ⟨38, true, (49259/500000)⟩, ⟨36, true, (27533/250000)⟩, ⟨456, true, (65287/500000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 22, 25, 33, 36, 37, 39, 40, 60, 61, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [19, 5, 49], ⟨13, true, (188341/500000)⟩⟩, ⟨.polynomial 40, [15, 61, 12], ⟨48, true, (198767/500000)⟩⟩, ⟨.polynomial 42, [65, 61, 12], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 43, [7, 62, 40], ⟨69, true, (65043/200000)⟩⟩, ⟨.polynomial 44, [52, 12, 42], ⟨139, true, (327187/1000000)⟩⟩, ⟨.polynomial 45, [48, 14, 45], ⟨146, true, (349781/1000000)⟩⟩, ⟨.polynomial 1, [24, 2, 71, 66, 32], ⟨36, true, (11019/100000)⟩⟩, ⟨.polynomial 2, [79, 24, 72, 65, 30], ⟨38, true, (98563/1000000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (98563/1000000)⟩, ⟨36, true, (11019/100000)⟩, ⟨146, true, (349781/1000000)⟩, ⟨139, true, (327187/1000000)⟩, ⟨69, true, (65043/200000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨48, true, (198767/500000)⟩, ⟨13, true, (188341/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [59, 54, 58, 57, 11], ⟨138, true, (61087/500000)⟩⟩, ⟨.polynomial 59, [1, 25, 9, 62, 40], ⟨389, true, (104401/1000000)⟩⟩, ⟨.polynomial 7, [8, 25, 10, 55, 38], ⟨489, true, (132031/1000000)⟩⟩, ⟨.polynomial 11, [8, 0, 11, 55, 41], ⟨589, true, (101/800)⟩⟩, ⟨.polynomial 14, [66, 72, 6, 4, 61, 10, 39], ⟨346, true, (37227/250000)⟩⟩, ⟨.polynomial 15, [62, 13, 52, 5, 8, 73, 40], ⟨369, true, (82071/500000)⟩⟩, ⟨.polynomial 19, [66, 82, 26, 20, 79, 70, 50], ⟨269, true, (18731/125000)⟩⟩, ⟨.polynomial 50, [79, 63, 22, 14, 78, 69, 37], ⟨47, true, (7073/62500)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (7073/62500)⟩, ⟨269, true, (18731/125000)⟩, ⟨369, true, (82071/500000)⟩, ⟨346, true, (37227/250000)⟩, ⟨589, true, (101/800)⟩, ⟨489, true, (132031/1000000)⟩, ⟨389, true, (104401/1000000)⟩, ⟨138, true, (61087/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [76, 11, 16, 65, 12, 7, 50], ⟨689, true, (205807/1000000)⟩⟩, ⟨.polynomial 23, [88, 3, 73, 82, 85, 69, 40], ⟨46, true, (147221/1000000)⟩⟩, ⟨.polynomial 26, [10, 55, 8, 22, 18, 65, 51], ⟨678, true, (53239/500000)⟩⟩, ⟨.polynomial 56, [32, 29, 74, 78, 83, 27, 54], ⟨479, true, (96303/1000000)⟩⟩, ⟨.polynomial 28, [13, 25, 69], ⟨13, true, (18837/50000)⟩⟩, ⟨.polynomial 29, [14, 25, 68], ⟨37, true, (68481/200000)⟩⟩, ⟨.polynomial 57, [15, 55, 8], ⟨69, false, (282499/500000)⟩⟩, ⟨.polynomial 31, [7, 85, 66], ⟨14, true, (9349/31250)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (9349/31250)⟩, ⟨69, false, (282499/500000)⟩, ⟨37, true, (68481/200000)⟩, ⟨13, true, (18837/50000)⟩, ⟨479, true, (96303/1000000)⟩, ⟨678, true, (53239/500000)⟩, ⟨46, true, (147221/1000000)⟩, ⟨689, true, (205807/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [6, 84, 35], ⟨48, true, (9939/25000)⟩⟩, ⟨.polynomial 51, [9, 84, 5], ⟨49, true, (302471/1000000)⟩⟩, ⟨.polynomial 34, [32, 11, 12], ⟨239, true, (444183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 14, 9, 20, 90, 28, 34], ⟨567, true, (118569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [61, 14, 24, 21, 3, 81, 17], ⟨468, true, (39421/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 72, 91, 13, 26, 73, 70], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 72, 92, 93, 12, 50, 24], ⟨467, true, (5119/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [8, 68, 90, 35, 96, 17], ⟨379, true, (35313/250000)⟩⟩]
def state29 : List Endpoint := [⟨379, true, (35313/250000)⟩, ⟨467, true, (5119/31250)⟩, ⟨579, true, (14901/125000)⟩, ⟨468, true, (39421/250000)⟩, ⟨567, true, (118569/1000000)⟩, ⟨239, true, (444183/1000000)⟩, ⟨49, true, (302471/1000000)⟩, ⟨48, true, (9939/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 69, 91, 36, 96, 52, 76], ⟨457, true, (112463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [59, 16, 29, 93, 25, 98], ⟨36, true, (110207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 17, 30, 94, 106, 92, 7], ⟨236, true, (65131/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,1, true⟩, [61, 18, 31, 95, 64, 56, 76], ⟨156, false, (10777/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 23, 92, 1, 105, 15, 12], ⟨16, true, (173673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 24, 93, 2, 39, 15, 21], ⟨67, true, (139321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [63, 25, 94, 3, 62, 93], ⟨356, false, (473891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 79, 11, 81, 109, 108, 107], ⟨27, true, (103877/1000000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (103877/1000000)⟩, ⟨356, false, (473891/1000000)⟩, ⟨67, true, (139321/1000000)⟩, ⟨16, true, (173673/1000000)⟩, ⟨156, false, (10777/15625)⟩, ⟨236, true, (65131/500000)⟩, ⟨36, true, (110207/1000000)⟩, ⟨457, true, (112463/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨27, true, (103877/1000000)⟩, ⟨356, false, (473891/1000000)⟩, ⟨67, true, (139321/1000000)⟩, ⟨16, true, (173673/1000000)⟩, ⟨236, true, (65131/500000)⟩, ⟨36, true, (110207/1000000)⟩, ⟨457, true, (112463/1000000)⟩, ⟨379, true, (35313/250000)⟩, ⟨467, true, (5119/31250)⟩, ⟨579, true, (14901/125000)⟩, ⟨468, true, (39421/250000)⟩, ⟨49, true, (302471/1000000)⟩, ⟨678, true, (53239/500000)⟩, ⟨46, true, (147221/1000000)⟩, ⟨369, true, (82071/500000)⟩, ⟨346, true, (37227/250000)⟩, ⟨589, true, (101/800)⟩, ⟨489, true, (132031/1000000)⟩, ⟨389, true, (104401/1000000)⟩, ⟨38, true, (98563/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 21, 22, 26, 27, 28, 29, 30, 32, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [12, 36], ⟨89, true, (88291/125000)⟩⟩, ⟨.polynomial 52, [6, 14, 16], ⟨34, true, (6349/15625)⟩⟩, ⟨.polynomial 38, [7, 5, 50], ⟨13, true, (4711/12500)⟩⟩, ⟨.polynomial 58, [35, 8, 17], ⟨69, false, (564981/1000000)⟩⟩, ⟨.polynomial 40, [17, 63, 14], ⟨48, true, (79581/200000)⟩⟩, ⟨.polynomial 42, [67, 63, 14], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 43, [8, 64, 42], ⟨69, true, (325321/1000000)⟩⟩, ⟨.polynomial 44, [54, 14, 44], ⟨139, true, (81813/250000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (81813/250000)⟩, ⟨69, true, (325321/1000000)⟩, ⟨59, true, (38151/125000)⟩, ⟨48, true, (79581/200000)⟩, ⟨69, false, (564981/1000000)⟩, ⟨13, true, (4711/12500)⟩, ⟨34, true, (6349/15625)⟩, ⟨89, true, (88291/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [50, 16, 47], ⟨146, true, (21863/62500)⟩⟩, ⟨.polynomial 1, [28, 2, 73, 68, 34], ⟨36, true, (110219/1000000)⟩⟩, ⟨.polynomial 2, [80, 28, 74, 67, 32], ⟨38, true, (6163/62500)⟩⟩, ⟨.polynomial 47, [61, 56, 60, 59, 12], ⟨138, true, (122197/1000000)⟩⟩, ⟨.polynomial 59, [1, 29, 11, 64, 42], ⟨389, true, (104527/1000000)⟩⟩, ⟨.polynomial 7, [8, 29, 12, 57, 40], ⟨489, true, (66129/500000)⟩⟩, ⟨.polynomial 9, [78, 50, 72, 28, 10], ⟨379, true, (17657/125000)⟩⟩, ⟨.polynomial 11, [9, 1, 14, 58, 44], ⟨589, true, (31589/250000)⟩⟩]
def state32 : List Endpoint := [⟨589, true, (31589/250000)⟩, ⟨379, true, (17657/125000)⟩, ⟨489, true, (66129/500000)⟩, ⟨389, true, (104527/1000000)⟩, ⟨138, true, (122197/1000000)⟩, ⟨38, true, (6163/62500)⟩, ⟨36, true, (110219/1000000)⟩, ⟨146, true, (21863/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [69, 75, 7, 5, 64, 11, 42], ⟨346, true, (74489/500000)⟩⟩, ⟨.polynomial 15, [65, 16, 55, 6, 9, 76, 43], ⟨369, true, (164191/1000000)⟩⟩, ⟨.polynomial 19, [69, 85, 29, 22, 82, 73, 53], ⟨269, true, (937/6250)⟩⟩, ⟨.polynomial 50, [82, 66, 25, 16, 81, 72, 40], ⟨47, true, (28299/250000)⟩⟩, ⟨.polynomial 55, [79, 12, 19, 68, 13, 8, 53], ⟨689, true, (51469/250000)⟩⟩, ⟨.polynomial 23, [90, 3, 76, 85, 88, 72, 43], ⟨46, true, (147231/1000000)⟩⟩, ⟨.polynomial 26, [11, 58, 9, 24, 21, 68, 54], ⟨678, true, (106539/1000000)⟩⟩, ⟨.polynomial 56, [21, 32, 77, 81, 86, 8, 57], ⟨479, true, (96357/1000000)⟩⟩]
def state33 : List Endpoint := [⟨479, true, (96357/1000000)⟩, ⟨678, true, (106539/1000000)⟩, ⟨46, true, (147231/1000000)⟩, ⟨689, true, (51469/250000)⟩, ⟨47, true, (28299/250000)⟩, ⟨269, true, (937/6250)⟩, ⟨369, true, (164191/1000000)⟩, ⟨346, true, (74489/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [14, 27, 72], ⟨13, true, (94223/250000)⟩⟩, ⟨.polynomial 29, [15, 27, 71], ⟨37, true, (17127/50000)⟩⟩, ⟨.polynomial 57, [16, 58, 8], ⟨69, false, (14123/25000)⟩⟩, ⟨.polynomial 31, [7, 88, 69], ⟨14, true, (74799/250000)⟩⟩, ⟨.polynomial 32, [6, 87, 38], ⟨48, true, (79583/200000)⟩⟩, ⟨.polynomial 51, [9, 87, 5], ⟨49, true, (302553/1000000)⟩⟩, ⟨.polynomial 34, [34, 11, 12], ⟨239, true, (444373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 13, 24, 21, 2, 83, 17], ⟨468, true, (157803/1000000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (157803/1000000)⟩, ⟨239, true, (444373/1000000)⟩, ⟨49, true, (302553/1000000)⟩, ⟨48, true, (79583/200000)⟩, ⟨14, true, (74799/250000)⟩, ⟨69, false, (14123/25000)⟩, ⟨37, true, (17127/50000)⟩, ⟨13, true, (94223/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 74, 93, 12, 26, 75, 72], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 74, 94, 95, 11, 53, 24], ⟨467, true, (163813/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [7, 70, 92, 36, 98, 16], ⟨379, true, (141279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 71, 93, 37, 98, 55, 78], ⟨457, true, (22493/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [61, 15, 29, 95, 25, 100], ⟨36, true, (27559/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 16, 30, 96, 107, 94, 6], ⟨236, true, (65141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 21, 93, 0, 106, 13, 10], ⟨16, true, (86853/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 22, 94, 1, 39, 13, 19], ⟨67, true, (69673/500000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (69673/500000)⟩, ⟨16, true, (86853/500000)⟩, ⟨236, true, (65141/500000)⟩, ⟨36, true, (27559/250000)⟩, ⟨457, true, (22493/200000)⟩, ⟨379, true, (141279/1000000)⟩, ⟨467, true, (163813/1000000)⟩, ⟨579, true, (119209/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (69673/500000)⟩, ⟨16, true, (86853/500000)⟩, ⟨236, true, (65141/500000)⟩, ⟨36, true, (27559/250000)⟩, ⟨457, true, (22493/200000)⟩, ⟨379, true, (141279/1000000)⟩, ⟨467, true, (163813/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨468, true, (157803/1000000)⟩, ⟨49, true, (302553/1000000)⟩, ⟨678, true, (106539/1000000)⟩, ⟨46, true, (147231/1000000)⟩, ⟨369, true, (164191/1000000)⟩, ⟨346, true, (74489/500000)⟩, ⟨589, true, (31589/250000)⟩, ⟨489, true, (66129/500000)⟩, ⟨389, true, (104527/1000000)⟩, ⟨38, true, (6163/62500)⟩, ⟨27, true, (103877/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 17, 18, 22, 23, 24, 26, 27, 29, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [23, 13, 53, 2, 22, 52], ⟨356, false, (59233/125000)⟩⟩, ⟨.polynomial 37, [11, 35], ⟨89, true, (706389/1000000)⟩⟩, ⟨.polynomial 52, [5, 13, 15], ⟨34, true, (81289/200000)⟩⟩, ⟨.polynomial 38, [6, 4, 49], ⟨13, true, (188471/500000)⟩⟩, ⟨.polynomial 58, [34, 7, 16], ⟨69, false, (564903/1000000)⟩⟩, ⟨.polynomial 40, [16, 62, 13], ⟨48, true, (199017/500000)⟩⟩, ⟨.polynomial 42, [66, 62, 13], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 43, [7, 63, 41], ⟨69, true, (162673/500000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (162673/500000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨48, true, (199017/500000)⟩, ⟨69, false, (564903/1000000)⟩, ⟨13, true, (188471/500000)⟩, ⟨34, true, (81289/200000)⟩, ⟨89, true, (706389/1000000)⟩, ⟨356, false, (59233/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [53, 13, 43], ⟨139, true, (327279/1000000)⟩⟩, ⟨.polynomial 45, [49, 15, 46], ⟨146, true, (349813/1000000)⟩⟩, ⟨.polynomial 1, [27, 2, 72, 67, 34], ⟨36, true, (55119/500000)⟩⟩, ⟨.polynomial 2, [79, 27, 73, 66, 32], ⟨38, true, (1541/15625)⟩⟩, ⟨.polynomial 47, [60, 55, 59, 58, 11], ⟨138, true, (30551/250000)⟩⟩, ⟨.polynomial 59, [1, 28, 11, 63, 42], ⟨389, true, (104567/1000000)⟩⟩, ⟨.polynomial 7, [8, 28, 12, 56, 40], ⟨489, true, (132331/1000000)⟩⟩, ⟨.polynomial 9, [77, 49, 71, 27, 10], ⟨379, true, (35321/250000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (35321/250000)⟩, ⟨489, true, (132331/1000000)⟩, ⟨389, true, (104567/1000000)⟩, ⟨138, true, (30551/250000)⟩, ⟨38, true, (1541/15625)⟩, ⟨36, true, (55119/500000)⟩, ⟨146, true, (349813/1000000)⟩, ⟨139, true, (327279/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 11, [9, 1, 14, 57, 44], ⟨589, true, (126389/1000000)⟩⟩, ⟨.polynomial 14, [68, 74, 7, 5, 63, 11, 42], ⟨346, true, (74501/500000)⟩⟩, ⟨.polynomial 15, [64, 16, 54, 6, 9, 75, 43], ⟨369, true, (10263/62500)⟩⟩, ⟨.polynomial 49, [65, 17, 62, 77, 6, 11, 49], ⟨168, true, (135943/1000000)⟩⟩, ⟨.polynomial 19, [69, 85, 29, 22, 82, 73, 53], ⟨269, true, (7497/50000)⟩⟩, ⟨.polynomial 50, [82, 66, 25, 17, 81, 72, 41], ⟨47, true, (22641/200000)⟩⟩, ⟨.polynomial 55, [79, 13, 20, 68, 14, 9, 53], ⟨689, true, (25737/125000)⟩⟩, ⟨.polynomial 23, [90, 4, 76, 85, 88, 72, 44], ⟨46, true, (29447/200000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (29447/200000)⟩, ⟨689, true, (25737/125000)⟩, ⟨47, true, (22641/200000)⟩, ⟨269, true, (7497/50000)⟩, ⟨168, true, (135943/1000000)⟩, ⟨369, true, (10263/62500)⟩, ⟨346, true, (74501/500000)⟩, ⟨589, true, (126389/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [12, 58, 10, 24, 22, 68, 54], ⟨678, true, (106557/1000000)⟩⟩, ⟨.polynomial 56, [22, 32, 77, 81, 86, 9, 57], ⟨479, true, (96377/1000000)⟩⟩, ⟨.polynomial 28, [15, 27, 72], ⟨13, true, (23559/62500)⟩⟩, ⟨.polynomial 29, [16, 27, 71], ⟨37, true, (42823/125000)⟩⟩, ⟨.polynomial 57, [17, 58, 9], ⟨69, false, (141221/250000)⟩⟩, ⟨.polynomial 31, [7, 88, 69], ⟨14, true, (59841/200000)⟩⟩, ⟨.polynomial 32, [6, 87, 38], ⟨48, true, (199019/500000)⟩⟩, ⟨.polynomial 51, [9, 87, 5], ⟨49, true, (151291/500000)⟩⟩]
def state39 : List Endpoint := [⟨49, true, (151291/500000)⟩, ⟨48, true, (199019/500000)⟩, ⟨14, true, (59841/200000)⟩, ⟨69, false, (141221/250000)⟩, ⟨37, true, (42823/125000)⟩, ⟨13, true, (23559/62500)⟩, ⟨479, true, (96377/1000000)⟩, ⟨678, true, (106557/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [34, 11, 13], ⟨239, true, (44443/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 14, 25, 22, 2, 83, 18], ⟨468, true, (157843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 73, 93, 94, 10, 53, 24], ⟨467, true, (81907/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [6, 69, 91, 35, 97, 16], ⟨379, true, (141291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 70, 92, 36, 97, 55, 77], ⟨457, true, (112467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [61, 14, 29, 94, 25, 99], ⟨36, true, (27561/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 15, 30, 95, 106, 93, 5], ⟨236, true, (8143/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 21, 92, 0, 105, 12, 9], ⟨16, true, (173717/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (173717/1000000)⟩, ⟨236, true, (8143/62500)⟩, ⟨36, true, (27561/250000)⟩, ⟨457, true, (112467/1000000)⟩, ⟨379, true, (141291/1000000)⟩, ⟨467, true, (81907/500000)⟩, ⟨468, true, (157843/1000000)⟩, ⟨239, true, (44443/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨16, true, (173717/1000000)⟩, ⟨236, true, (8143/62500)⟩, ⟨36, true, (27561/250000)⟩, ⟨457, true, (112467/1000000)⟩, ⟨379, true, (141291/1000000)⟩, ⟨467, true, (81907/500000)⟩, ⟨468, true, (157843/1000000)⟩, ⟨49, true, (151291/500000)⟩, ⟨37, true, (42823/125000)⟩, ⟨678, true, (106557/1000000)⟩, ⟨46, true, (29447/200000)⟩, ⟨47, true, (22641/200000)⟩, ⟨168, true, (135943/1000000)⟩, ⟨369, true, (10263/62500)⟩, ⟨346, true, (74501/500000)⟩, ⟨589, true, (126389/1000000)⟩, ⟨489, true, (132331/1000000)⟩, ⟨389, true, (104567/1000000)⟩, ⟨38, true, (1541/15625)⟩, ⟨59, true, (305209/1000000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨27, true, (103877/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 12, 15, 16, 18, 20, 21, 22, 23, 25, 26, 28, 33, 47, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [26, 14, 56, 1, 21, 8, 11], ⟨67, true, (69677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [27, 15, 57, 2, 26, 56], ⟨356, false, (7404/15625)⟩⟩, ⟨.polynomial 37, [11, 39], ⟨89, true, (706407/1000000)⟩⟩, ⟨.polynomial 52, [5, 13, 17], ⟨34, true, (406481/1000000)⟩⟩, ⟨.polynomial 38, [6, 4, 53], ⟨13, true, (376961/1000000)⟩⟩, ⟨.polynomial 58, [38, 7, 18], ⟨69, false, (282439/500000)⟩⟩, ⟨.polynomial 40, [16, 66, 12], ⟨48, true, (199039/500000)⟩⟩, ⟨.polynomial 53, [7, 67, 19], ⟨18, true, (20133/50000)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (20133/50000)⟩, ⟨48, true, (199039/500000)⟩, ⟨69, false, (282439/500000)⟩, ⟨13, true, (376961/1000000)⟩, ⟨34, true, (406481/1000000)⟩, ⟨89, true, (706407/1000000)⟩, ⟨356, false, (7404/15625)⟩, ⟨67, true, (69677/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [7, 67, 45], ⟨69, true, (162677/500000)⟩⟩, ⟨.polynomial 44, [57, 13, 47], ⟨139, true, (327291/1000000)⟩⟩, ⟨.polynomial 45, [53, 15, 50], ⟨146, true, (174907/500000)⟩⟩, ⟨.polynomial 1, [29, 2, 75, 71, 38], ⟨36, true, (22049/200000)⟩⟩, ⟨.polynomial 2, [82, 29, 76, 70, 36], ⟨38, true, (98629/1000000)⟩⟩, ⟨.polynomial 47, [64, 59, 63, 62, 11], ⟨138, true, (61103/500000)⟩⟩, ⟨.polynomial 59, [1, 30, 11, 67, 46], ⟨389, true, (5229/50000)⟩⟩, ⟨.polynomial 7, [8, 30, 12, 60, 44], ⟨489, true, (26471/200000)⟩⟩]
def state42 : List Endpoint := [⟨489, true, (26471/200000)⟩, ⟨389, true, (5229/50000)⟩, ⟨138, true, (61103/500000)⟩, ⟨38, true, (98629/1000000)⟩, ⟨36, true, (22049/200000)⟩, ⟨146, true, (174907/500000)⟩, ⟨139, true, (327291/1000000)⟩, ⟨69, true, (162677/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 9, [80, 53, 75, 29, 10], ⟨379, true, (141293/1000000)⟩⟩, ⟨.polynomial 11, [36, 1, 14, 61, 48], ⟨589, true, (79/625)⟩⟩, ⟨.polynomial 54, [75, 78, 7, 84, 74, 10, 50], ⟨126, true, (15159/100000)⟩⟩, ⟨.polynomial 14, [73, 79, 8, 6, 68, 12, 47], ⟨346, true, (14901/100000)⟩⟩, ⟨.polynomial 15, [69, 17, 59, 7, 10, 80, 48], ⟨369, true, (82107/500000)⟩⟩, ⟨.polynomial 18, [76, 88, 84, 22, 86, 77, 57], ⟨256, true, (50447/500000)⟩⟩, ⟨.polynomial 19, [74, 89, 29, 23, 86, 78, 58], ⟨269, true, (149947/1000000)⟩⟩, ⟨.polynomial 50, [86, 71, 26, 18, 85, 77, 46], ⟨47, true, (14151/125000)⟩⟩]
def state43 : List Endpoint := [⟨47, true, (14151/125000)⟩, ⟨269, true, (149947/1000000)⟩, ⟨256, true, (50447/500000)⟩, ⟨369, true, (82107/500000)⟩, ⟨346, true, (14901/100000)⟩, ⟨126, true, (15159/100000)⟩, ⟨589, true, (79/625)⟩, ⟨379, true, (141293/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [84, 14, 21, 73, 15, 10, 58], ⟨689, true, (205903/1000000)⟩⟩, ⟨.polynomial 23, [94, 4, 81, 89, 92, 77, 49], ⟨46, true, (36809/250000)⟩⟩, ⟨.polynomial 26, [13, 63, 11, 25, 23, 73, 59], ⟨678, true, (106563/1000000)⟩⟩, ⟨.polynomial 56, [23, 47, 82, 86, 90, 10, 62], ⟨479, true, (1506/15625)⟩⟩, ⟨.polynomial 28, [16, 28, 77], ⟨13, true, (188481/500000)⟩⟩, ⟨.polynomial 29, [17, 28, 76], ⟨37, true, (342599/1000000)⟩⟩, ⟨.polynomial 57, [18, 63, 9], ⟨69, false, (564871/1000000)⟩⟩, ⟨.polynomial 31, [7, 92, 74], ⟨14, true, (37401/125000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (37401/125000)⟩, ⟨69, false, (564871/1000000)⟩, ⟨37, true, (342599/1000000)⟩, ⟨13, true, (188481/500000)⟩, ⟨479, true, (1506/15625)⟩, ⟨678, true, (106563/1000000)⟩, ⟨46, true, (36809/250000)⟩, ⟨689, true, (205903/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨14, true, (37401/125000)⟩, ⟨69, false, (564871/1000000)⟩, ⟨37, true, (342599/1000000)⟩, ⟨13, true, (188481/500000)⟩, ⟨479, true, (1506/15625)⟩, ⟨678, true, (106563/1000000)⟩, ⟨46, true, (36809/250000)⟩, ⟨689, true, (205903/1000000)⟩, ⟨47, true, (14151/125000)⟩, ⟨269, true, (149947/1000000)⟩, ⟨256, true, (50447/500000)⟩, ⟨369, true, (82107/500000)⟩, ⟨346, true, (14901/100000)⟩, ⟨126, true, (15159/100000)⟩, ⟨589, true, (79/625)⟩, ⟨489, true, (26471/200000)⟩, ⟨389, true, (5229/50000)⟩, ⟨38, true, (98629/1000000)⟩, ⟨36, true, (22049/200000)⟩, ⟨146, true, (174907/500000)⟩, ⟨69, true, (162677/500000)⟩, ⟨67, true, (69677/500000)⟩, ⟨236, true, (8143/62500)⟩, ⟨457, true, (112467/1000000)⟩, ⟨468, true, (157843/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨27, true, (103877/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 23, 31, 33, 35, 38, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [6, 61, 24], ⟨48, true, (398079/1000000)⟩⟩, ⟨.polynomial 51, [9, 61, 5], ⟨49, true, (4728/15625)⟩⟩, ⟨.polynomial 34, [24, 11, 13], ⟨239, true, (444449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [40, 14, 23, 21, 2, 58, 18], ⟨468, true, (157857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [39, 49, 66, 67, 70, 14, 17], ⟨267, true, (3199/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 50, 67, 68, 11, 32, 24], ⟨467, true, (32763/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [7, 46, 66, 27, 71, 17], ⟨379, true, (28259/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [39, 14, 27, 68, 24, 72], ⟨36, true, (110247/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (110247/1000000)⟩, ⟨379, true, (28259/200000)⟩, ⟨467, true, (32763/200000)⟩, ⟨267, true, (3199/31250)⟩, ⟨468, true, (157857/1000000)⟩, ⟨239, true, (444449/1000000)⟩, ⟨49, true, (4728/15625)⟩, ⟨48, true, (398079/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [40, 15, 28, 69, 77, 67, 5], ⟨236, true, (13029/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [40, 21, 67, 0, 76, 12, 9], ⟨16, true, (173721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [41, 22, 68, 1, 36, 12, 18], ⟨67, true, (139357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [42, 23, 69, 2, 41, 68], ⟨356, false, (473853/1000000)⟩⟩, ⟨.polynomial 37, [17, 52], ⟨89, true, (706413/1000000)⟩⟩, ⟨.polynomial 38, [5, 3, 64], ⟨13, true, (47121/125000)⟩⟩, ⟨.polynomial 61, [6, 3, 63], ⟨37, true, (85651/250000)⟩⟩, ⟨.polynomial 58, [52, 7, 26], ⟨69, false, (564869/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, false, (564869/1000000)⟩, ⟨37, true, (85651/250000)⟩, ⟨13, true, (47121/125000)⟩, ⟨89, true, (706413/1000000)⟩, ⟨356, false, (473853/1000000)⟩, ⟨67, true, (139357/1000000)⟩, ⟨16, true, (173721/1000000)⟩, ⟨236, true, (13029/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [22, 77, 12], ⟨48, true, (398093/1000000)⟩⟩, ⟨.polynomial 43, [6, 77, 57], ⟨69, true, (325357/1000000)⟩⟩, ⟨.polynomial 62, [9, 13, 67], ⟨237, true, (162829/500000)⟩⟩, ⟨.polynomial 44, [69, 12, 60], ⟨139, true, (65459/200000)⟩⟩, ⟨.polynomial 45, [66, 14, 63], ⟨146, true, (69963/200000)⟩⟩, ⟨.polynomial 2, [90, 37, 86, 80, 50], ⟨38, true, (9863/100000)⟩⟩, ⟨.polynomial 47, [75, 70, 74, 73, 10], ⟨138, true, (122207/1000000)⟩⟩, ⟨.polynomial 59, [1, 38, 10, 78, 59], ⟨389, true, (13073/125000)⟩⟩]
def state47 : List Endpoint := [⟨389, true, (13073/125000)⟩, ⟨138, true, (122207/1000000)⟩, ⟨38, true, (9863/100000)⟩, ⟨146, true, (69963/200000)⟩, ⟨139, true, (65459/200000)⟩, ⟨237, true, (162829/500000)⟩, ⟨69, true, (325357/1000000)⟩, ⟨48, true, (398093/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨389, true, (13073/125000)⟩, ⟨138, true, (122207/1000000)⟩, ⟨38, true, (9863/100000)⟩, ⟨146, true, (69963/200000)⟩, ⟨139, true, (65459/200000)⟩, ⟨237, true, (162829/500000)⟩, ⟨69, true, (325357/1000000)⟩, ⟨48, true, (398093/1000000)⟩, ⟨69, false, (564869/1000000)⟩, ⟨37, true, (85651/250000)⟩, ⟨13, true, (47121/125000)⟩, ⟨89, true, (706413/1000000)⟩, ⟨356, false, (473853/1000000)⟩, ⟨67, true, (139357/1000000)⟩, ⟨236, true, (13029/100000)⟩, ⟨36, true, (110247/1000000)⟩, ⟨267, true, (3199/31250)⟩, ⟨49, true, (4728/15625)⟩, ⟨46, true, (36809/250000)⟩, ⟨369, true, (82107/500000)⟩, ⟨589, true, (79/625)⟩, ⟨457, true, (112467/1000000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨27, true, (103877/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 22, 30, 35, 38, 47, 49, 50, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 73, 74, 75, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [7, 20, 11, 39, 29], ⟨489, true, (66181/500000)⟩⟩, ⟨.polynomial 9, [54, 35, 49, 20, 9], ⟨379, true, (8831/62500)⟩⟩, ⟨.polynomial 14, [47, 51, 5, 4, 44, 9, 30], ⟨346, true, (37253/250000)⟩⟩, ⟨.polynomial 15, [45, 14, 39, 5, 7, 52, 31], ⟨369, true, (32843/200000)⟩⟩, ⟨.polynomial 19, [47, 58, 21, 18, 57, 50, 37], ⟨269, true, (149949/1000000)⟩⟩, ⟨.polynomial 50, [57, 46, 26, 15, 56, 50, 29], ⟨47, true, (113209/1000000)⟩⟩, ⟨.polynomial 55, [55, 10, 17, 48, 12, 7, 38], ⟨689, true, (41181/200000)⟩⟩, ⟨.polynomial 26, [9, 41, 7, 20, 18, 47, 38], ⟨678, true, (21313/200000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (21313/200000)⟩, ⟨689, true, (41181/200000)⟩, ⟨47, true, (113209/1000000)⟩, ⟨269, true, (149949/1000000)⟩, ⟨369, true, (32843/200000)⟩, ⟨346, true, (37253/250000)⟩, ⟨379, true, (8831/62500)⟩, ⟨489, true, (66181/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [2, 58, 46], ⟨14, true, (299209/1000000)⟩⟩, ⟨.polynomial 63, [50, 7, 44], ⟨139, true, (5114/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [41, 6, 16, 25, 17, 54, 9], ⟨468, true, (157861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [38, 4, 17, 60, 13, 64], ⟨36, true, (13781/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [38, 9, 58, 26, 67, 22, 3], ⟨16, true, (86861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 10, 59, 27, 36, 22, 7], ⟨67, true, (69679/500000)⟩⟩, ⟨.polynomial 37, [6, 48], ⟨89, true, (141283/200000)⟩⟩, ⟨.polynomial 38, [3, 2, 57], ⟨13, true, (37697/100000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (37697/100000)⟩, ⟨89, true, (141283/200000)⟩, ⟨67, true, (69679/500000)⟩, ⟨16, true, (86861/500000)⟩, ⟨36, true, (13781/125000)⟩, ⟨468, true, (157861/1000000)⟩, ⟨139, true, (5114/15625)⟩, ⟨14, true, (299209/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (37697/100000)⟩, ⟨89, true, (141283/200000)⟩, ⟨67, true, (69679/500000)⟩, ⟨16, true, (86861/500000)⟩, ⟨36, true, (13781/125000)⟩, ⟨468, true, (157861/1000000)⟩, ⟨139, true, (5114/15625)⟩, ⟨269, true, (149949/1000000)⟩, ⟨489, true, (66181/500000)⟩, ⟨389, true, (13073/125000)⟩, ⟨146, true, (69963/200000)⟩, ⟨237, true, (162829/500000)⟩, ⟨356, false, (473853/1000000)⟩, ⟨236, true, (13029/100000)⟩, ⟨267, true, (3199/31250)⟩, ⟨46, true, (36809/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 11, 15, 16, 19, 21, 28, 30, 32, 34, 38, 41, 44, 46, 47, 50, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 69, 70, 72, 73] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [4, 2, 24], ⟨37, true, (171303/500000)⟩⟩, ⟨.polynomial 40, [16, 33, 6], ⟨48, true, (398097/1000000)⟩⟩, ⟨.polynomial 2, [38, 11, 35, 32, 19], ⟨38, true, (98631/1000000)⟩⟩, ⟨.polynomial 59, [0, 11, 4, 30, 22], ⟨389, true, (20917/200000)⟩⟩, ⟨.polynomial 14, [32, 36, 14, 1, 29, 2, 22], ⟨346, true, (149013/1000000)⟩⟩, ⟨.polynomial 15, [30, 6, 27, 2, 11, 37, 23], ⟨369, true, (20527/125000)⟩⟩, ⟨.polynomial 23, [41, 0, 35, 39, 40, 32, 23], ⟨46, true, (147237/1000000)⟩⟩, ⟨.polynomial 26, [4, 28, 3, 9, 8, 31, 27], ⟨678, true, (53283/500000)⟩⟩]
def state50 : List Endpoint := [⟨678, true, (53283/500000)⟩, ⟨46, true, (147237/1000000)⟩, ⟨369, true, (20527/125000)⟩, ⟨346, true, (149013/1000000)⟩, ⟨389, true, (20917/200000)⟩, ⟨38, true, (98631/1000000)⟩, ⟨48, true, (398097/1000000)⟩, ⟨37, true, (171303/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 32, [1, 40, 13], ⟨48, true, (199049/500000)⟩⟩, ⟨.polynomial 64, [11, 41, 1], ⟨78, true, (84731/250000)⟩⟩, ⟨.polynomial 65, [23, 39, 5], ⟨234, true, (372303/1000000)⟩⟩, ⟨.polynomial 34, [24, 18, 5], ⟨239, true, (88891/200000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (88891/200000)⟩, ⟨234, true, (372303/1000000)⟩, ⟨78, true, (84731/250000)⟩, ⟨48, true, (199049/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-37697/100000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-199049/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-141283/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-372303/1000000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-88891/200000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-13029/100000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-86861/500000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-162829/500000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-3199/31250),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-171303/500000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-84731/250000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation22
def factor22 : Polynomial := [((473853/1000000),[4, 13]), ((821191/1000000),[2, 13]), ((-473853/1000000),[12]), ((-821191/1000000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (37697/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((37697/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (199049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((199049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (141283/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((141283/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (372303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((372303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (88891/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((88891/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (13029/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((13029/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (86861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((86861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (162829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((162829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (3199/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((3199/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (171303/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((171303/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (84731/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((84731/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (473853/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((473853/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((62957/500000),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(8621/10000)), ((328507/500000),(220/251)), ((328507/500000),(8621/10000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((88599/500000),(213557/500000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((12631/62500),(528279/1000000)), ((840857/1000000),1)]

def box0 : Box := [((31/251),(223203/500000)), ((31/251),(260199/500000)), ((355343/500000),(220/251)), ((521603/1000000),(220/251)), ((529671/1000000),(220/251)), ((276797/500000),(220/251)), ((43301/200000),(161721/250000)), ((31/251),(134121/250000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((161191/200000),1), ((31/251),(478397/1000000)), ((31/251),(528279/1000000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(355343/500000)⟩, ⟨0,13,true,(52137/62500)⟩, ⟨1,0,false,(223203/500000)⟩, ⟨1,5,true,(276797/500000)⟩, ⟨2,3,true,(521603/1000000)⟩, ⟨2,11,false,(478397/1000000)⟩, ⟨3,10,true,(161191/200000)⟩, ⟨4,12,false,(528279/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(223203/500000)), ((31/251),(10801/25000)), ((355343/500000),(220/251)), ((521603/1000000),(220/251)), ((529671/1000000),(220/251)), ((276797/500000),(220/251)), ((254161/1000000),(7467/12500)), ((17303/100000),(134121/250000)), ((31/251),(110777/200000)), ((432487/1000000),(156699/200000)), ((857557/1000000),1), ((31/251),(478397/1000000)), ((31/251),(528279/1000000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(451731/1000000)⟩, ⟨6,1,false,(10801/25000)⟩, ⟨7,10,true,(857557/1000000)⟩, ⟨8,7,true,(17303/100000)⟩, ⟨9,6,true,(23071/100000)⟩, ⟨10,6,false,(7467/12500)⟩, ⟨11,9,true,(432487/1000000)⟩, ⟨12,6,true,(254161/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(223203/500000)), ((31/251),(162183/500000)), ((355343/500000),(220/251)), ((119347/200000),(220/251)), ((529671/1000000),(220/251)), ((276797/500000),(220/251)), ((89223/200000),(7467/12500)), ((43301/200000),(1471/4000)), ((74821/500000),(503037/1000000)), ((88701/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(478397/1000000)), ((31/251),(528279/1000000)), ((52137/62500),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(503037/1000000)⟩, ⟨14,7,true,(43301/200000)⟩, ⟨15,8,true,(74821/500000)⟩, ⟨16,1,false,(162183/500000)⟩, ⟨16,3,true,(119347/200000)⟩, ⟨16,6,true,(89223/200000)⟩, ⟨16,7,false,(1471/4000)⟩, ⟨17,9,true,(88701/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(223203/500000)), ((31/251),(162183/500000)), ((717351/1000000),(220/251)), ((119347/200000),(220/251)), ((119347/200000),(220/251)), ((119347/200000),(220/251)), ((89223/200000),(7467/12500)), ((43301/200000),(182949/500000)), ((74821/500000),(503037/1000000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(478397/1000000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(462429/1000000)⟩, ⟨19,5,true,(119347/200000)⟩, ⟨20,9,true,(115879/250000)⟩, ⟨21,4,true,(119347/200000)⟩, ⟨22,7,false,(182949/500000)⟩, ⟨0,2,true,(717351/1000000)⟩, ⟨0,13,true,(840857/1000000)⟩, ⟨7,10,true,(863283/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(383109/1000000)), ((31/251),(162183/500000)), ((733371/1000000),(220/251)), ((119347/200000),(220/251)), ((119347/200000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((30803/200000),(213557/500000)), ((115879/250000),(156699/200000)), ((863283/1000000),1), ((31/251),(365079/1000000)), ((31/251),(528279/1000000)), ((840857/1000000),1)]
def cutGroup4 : List Cut := [⟨10,2,true,(733371/1000000)⟩, ⟨10,5,true,(328507/500000)⟩, ⟨10,6,false,(110777/200000)⟩, ⟨10,7,false,(12971/40000)⟩, ⟨13,8,false,(213557/500000)⟩, ⟨14,0,false,(383109/1000000)⟩, ⟨14,11,false,(365079/1000000)⟩, ⟨15,8,true,(30803/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(8621/10000)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((88599/500000),(213557/500000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((12631/62500),(528279/1000000)), ((840857/1000000),1)]
def cutGroup5 : List Cut := [⟨16,1,false,(266629/1000000)⟩, ⟨16,3,true,(328507/500000)⟩, ⟨21,4,true,(328507/500000)⟩, ⟨7,10,true,(175409/200000)⟩, ⟨23,12,true,(12631/62500)⟩, ⟨14,0,false,(380603/1000000)⟩, ⟨15,8,true,(88599/500000)⟩, ⟨24,3,false,(8621/10000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨25,5,false,(8621/10000)⟩, ⟨26,1,true,(62957/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-128248080117/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5370370720533/25100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-75469253837/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-18186040797/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((137566631/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3190196223/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-8259438219/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-224347879341/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-6189013353/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-49286334457/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-59743773441/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2200692537/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-38721229911/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-4834777309479/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨156, false, (322404932233/502000000000)⟩, ⟨145, false, (171493/500000)⟩, ⟨369, false, (17820434253729/50200000000000)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨346, false, (206361987767/502000000000)⟩, ⟨269, false, (41147721609/100000000000)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨239, false, (94197793/125500000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨16, false, (205366267767/502000000000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (3079248937/12600200000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨469, true, (59743773441/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (6675436303/10000000000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (194051232601/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (521091970859/2510000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨34, true, (64603043781347/125500000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (24034257/125500000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (322404932233/502000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((322404932233/502000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (171493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((171493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (17820434253729/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((17820434253729/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (206361987767/502000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((206361987767/502000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (41147721609/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((41147721609/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (810221343453/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((810221343453/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (94197793/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((94197793/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (812079173453/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((812079173453/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (812079173453/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((812079173453/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (1464215282319/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((1464215282319/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (1853871/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((1853871/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (205366267767/502000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((205366267767/502000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (1853871/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((1853871/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (3079248937/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((3079248937/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20392581/31500500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20392581/31500500))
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
    cap_seed hs (0,3,4) true (201460693/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((201460693/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (59743773441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-59743773441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1379/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1379/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (6675436303/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-6675436303/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (41745442787297/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-41745442787297/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (194051232601/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-194051232601/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (521091970859/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-521091970859/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (553438527201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553438527201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (49539307/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-49539307/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (24034257/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-24034257/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11965302114949/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11965302114949/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (1,[123, 346]), (-1,[236, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 52, 61, 53, 11], ⟨36, true, (27029/250000)⟩⟩, ⟨.polynomial 1, [66, 38, 0, 42, 20], ⟨346, true, (7347/40000)⟩⟩, ⟨.polynomial 2, [64, 41, 63, 42, 23], ⟨389, true, (125303/1000000)⟩⟩, ⟨.polynomial 3, [67, 40, 2, 41, 6], ⟨13, true, (319887/1000000)⟩⟩, ⟨.polynomial 3, [68, 41, 3, 42, 23], ⟨356, true, (212663/1000000)⟩⟩, ⟨.polynomial 4, [4, 40, 66, 42, 24], ⟨369, true, (146293/1000000)⟩⟩, ⟨.polynomial 5, [47, 39, 46, 43, 11], ⟨138, true, (84839/500000)⟩⟩, ⟨.polynomial 6, [49, 33, 45, 38, 8], ⟨359, true, (214491/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (214491/1000000)⟩, ⟨138, true, (84839/500000)⟩, ⟨369, true, (146293/1000000)⟩, ⟨356, true, (212663/1000000)⟩, ⟨13, true, (319887/1000000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨346, true, (7347/40000)⟩, ⟨36, true, (27029/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [46, 32, 45, 34, 8], ⟨139, true, (151729/500000)⟩⟩, ⟨.polynomial 8, [8, 31, 61, 43, 11], ⟨67, true, (12677/125000)⟩⟩, ⟨.polynomial 9, [71, 32, 61, 4, 22], ⟨379, true, (41863/250000)⟩⟩, ⟨.polynomial 10, [63, 8, 61, 5, 28], ⟨689, true, (163753/1000000)⟩⟩, ⟨.polynomial 11, [63, 0, 62, 34, 24], ⟨789, true, (42733/250000)⟩⟩, ⟨.polynomial 12, [55, 68, 45, 76, 54, 71, 17], ⟨47, true, (15839/125000)⟩⟩, ⟨.polynomial 13, [58, 64, 43, 80, 57, 67, 20], ⟨48, true, (7687/25000)⟩⟩, ⟨.polynomial 14, [53, 68, 43, 77, 52, 72, 18], ⟨18, true, (357373/1000000)⟩⟩]
def state1 : List Endpoint := [⟨18, true, (357373/1000000)⟩, ⟨48, true, (7687/25000)⟩, ⟨47, true, (15839/125000)⟩, ⟨789, true, (42733/250000)⟩, ⟨689, true, (163753/1000000)⟩, ⟨379, true, (41863/250000)⟩, ⟨67, true, (12677/125000)⟩, ⟨139, true, (151729/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [53, 66, 40, 78, 7, 69, 29], ⟨369, true, (10407/62500)⟩⟩, ⟨.polynomial 16, [54, 67, 50, 71, 10, 69, 34], ⟨168, true, (14461/100000)⟩⟩, ⟨.polynomial 17, [0, 89, 71, 63, 2, 62, 25], ⟨16, true, (188837/1000000)⟩⟩, ⟨.polynomial 17, [1, 90, 72, 64, 3, 63, 33], ⟨248, true, (74501/250000)⟩⟩, ⟨.polynomial 18, [57, 0, 53, 65, 13, 64, 30], ⟨168, true, (32329/200000)⟩⟩, ⟨.polynomial 19, [92, 58, 65, 17, 89, 62, 30], ⟨46, true, (167809/1000000)⟩⟩, ⟨.polynomial 20, [0, 15, 75, 63, 7, 59, 41], ⟨468, true, (182539/1000000)⟩⟩, ⟨.polynomial 21, [82, 16, 76, 61, 80, 60, 42], ⟨568, true, (115883/500000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (115883/500000)⟩, ⟨468, true, (182539/1000000)⟩, ⟨46, true, (167809/1000000)⟩, ⟨168, true, (32329/200000)⟩, ⟨248, true, (74501/250000)⟩, ⟨16, true, (188837/1000000)⟩, ⟨168, true, (14461/100000)⟩, ⟨369, true, (10407/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [95, 7, 68, 85, 92, 63, 32], ⟨46, true, (33901/200000)⟩⟩, ⟨.polynomial 23, [95, 55, 83, 70, 92, 57, 41], ⟨257, true, (24841/200000)⟩⟩, ⟨.polynomial 24, [88, 48, 23, 16, 76, 60, 43], ⟨678, true, (1637/15625)⟩⟩, ⟨.polynomial 25, [99, 3, 76, 80, 97, 60, 47], ⟨268, true, (47217/500000)⟩⟩, ⟨.polynomial 26, [27, 18, 62], ⟨37, true, (75633/250000)⟩⟩, ⟨.polynomial 27, [46, 80, 18], ⟨37, false, (143259/250000)⟩⟩, ⟨.polynomial 28, [5, 83, 7], ⟨48, true, (111261/250000)⟩⟩, ⟨.polynomial 29, [12, 84, 10], ⟨18, true, (221741/500000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (221741/500000)⟩, ⟨48, true, (111261/250000)⟩, ⟨37, false, (143259/250000)⟩, ⟨37, true, (75633/250000)⟩, ⟨268, true, (47217/500000)⟩, ⟨678, true, (1637/15625)⟩, ⟨257, true, (24841/200000)⟩, ⟨46, true, (33901/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [22, 83, 54], ⟨69, true, (35927/125000)⟩⟩, ⟨.polynomial 31, [81, 77, 31], ⟨234, true, (188863/500000)⟩⟩, ⟨.polynomial 32, [78, 6, 11], ⟨248, true, (369973/1000000)⟩⟩, ⟨.polynomial 33, [1], ⟨123, true, (188863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [55, 73, 17, 35, 96, 78, 68], ⟨456, true, (3413/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [7, 71, 27, 36, 87, 34, 24], ⟨689, true, (226207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 68, 93, 24, 94, 69, 64], ⟨579, true, (5821/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 15, 92, 98, 111, 88, 86], ⟨236, true, (26531/200000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (26531/200000)⟩, ⟨579, true, (5821/50000)⟩, ⟨689, true, (226207/1000000)⟩, ⟨456, true, (3413/25000)⟩, ⟨123, true, (188863/500000)⟩, ⟨248, true, (369973/1000000)⟩, ⟨234, true, (188863/500000)⟩, ⟨69, true, (35927/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨236, true, (26531/200000)⟩, ⟨579, true, (5821/50000)⟩, ⟨689, true, (226207/1000000)⟩, ⟨456, true, (3413/25000)⟩, ⟨123, true, (188863/500000)⟩, ⟨248, true, (369973/1000000)⟩, ⟨234, true, (188863/500000)⟩, ⟨69, true, (35927/125000)⟩, ⟨18, true, (221741/500000)⟩, ⟨48, true, (111261/250000)⟩, ⟨37, true, (75633/250000)⟩, ⟨678, true, (1637/15625)⟩, ⟨257, true, (24841/200000)⟩, ⟨168, true, (32329/200000)⟩, ⟨16, true, (188837/1000000)⟩, ⟨369, true, (10407/62500)⟩, ⟨47, true, (15839/125000)⟩, ⟨67, true, (12677/125000)⟩, ⟨359, true, (214491/1000000)⟩, ⟨138, true, (84839/500000)⟩, ⟨356, true, (212663/1000000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨346, true, (7347/40000)⟩, ⟨156, false, (322404932233/502000000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨36, false, (3079248937/12600200000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (521091970859/2510000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (24034257/125500000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 21, 23, 26, 30, 32, 33, 35, 37, 38, 40, 44, 47, 49, 50, 51, 52, 53, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 91, 93, 94, 95, 98, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 0,3, true⟩, [29, 36, 57, 17, 33, 32], ⟨37, false, (109999/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [30, 37, 58, 18, 66, 21, 19], ⟨357, true, (62207/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [31, 38, 59, 19, 65, 17], ⟨379, true, (85741/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 39, 60, 20, 65, 6, 46], ⟨457, true, (12247/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [32, 6, 11, 62, 68, 67], ⟨36, true, (27289/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [32, 27, 58, 5, 72, 15, 21], ⟨67, true, (5201/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [33, 28, 59, 6, 10, 60], ⟨126, true, (9449/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [34, 29, 60, 7, 19, 5, 3], ⟨567, true, (150063/1000000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (150063/1000000)⟩, ⟨126, true, (9449/50000)⟩, ⟨67, true, (5201/40000)⟩, ⟨36, true, (27289/250000)⟩, ⟨457, true, (12247/100000)⟩, ⟨379, true, (85741/500000)⟩, ⟨357, true, (62207/200000)⟩, ⟨37, false, (109999/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [34, 56, 1, 8, 14, 59], ⟨346, true, (9449/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [35, 57, 2, 9, 64, 61, 53], ⟨456, true, (8659/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [33, 49, 2, 51, 80, 79, 78], ⟨27, true, (1676/15625)⟩⟩, ⟨.polynomial 34, [22, 47], ⟨89, true, (352309/500000)⟩⟩, ⟨.polynomial 35, [7, 26, 60], ⟨13, true, (390993/1000000)⟩⟩, ⟨.polynomial 36, [74, 70, 14], ⟨59, true, (15121/50000)⟩⟩, ⟨.polynomial 37, [8, 71, 50], ⟨69, true, (12641/40000)⟩⟩, ⟨.polynomial 38, [15, 68, 6], ⟨234, true, (82927/200000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (82927/200000)⟩, ⟨69, true, (12641/40000)⟩, ⟨59, true, (15121/50000)⟩, ⟨13, true, (390993/1000000)⟩, ⟨89, true, (352309/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨456, true, (8659/62500)⟩, ⟨346, true, (9449/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [16, 9, 64], ⟨123, true, (82927/200000)⟩⟩, ⟨.polynomial 40, [64, 14, 54], ⟨139, true, (178741/500000)⟩⟩, ⟨.polynomial 0, [82, 3, 81, 76, 46], ⟨36, true, (28173/250000)⟩⟩, ⟨.polynomial 41, [2, 72, 19, 73, 46], ⟨126, true, (38857/200000)⟩⟩, ⟨.polynomial 42, [4, 68, 20, 71, 46], ⟨346, true, (38857/200000)⟩⟩, ⟨.polynomial 11, [78, 23, 9, 57, 50], ⟨789, true, (185493/1000000)⟩⟩, ⟨.polynomial 15, [70, 10, 60, 86, 4, 80, 52], ⟨369, true, (174651/1000000)⟩⟩, ⟨.polynomial 43, [75, 82, 67, 86, 74, 9, 47], ⟨49, true, (43623/125000)⟩⟩]
def state7 : List Endpoint := [⟨49, true, (43623/125000)⟩, ⟨369, true, (174651/1000000)⟩, ⟨789, true, (185493/1000000)⟩, ⟨346, true, (38857/200000)⟩, ⟨126, true, (38857/200000)⟩, ⟨36, true, (28173/250000)⟩, ⟨139, true, (178741/500000)⟩, ⟨123, true, (82927/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [37, 95, 82, 78, 32, 77, 49], ⟨16, true, (206273/1000000)⟩⟩, ⟨.polynomial 18, [73, 30, 70, 79, 44, 78, 52], ⟨168, true, (171989/1000000)⟩⟩, ⟨.polynomial 44, [75, 94, 2, 26, 89, 79, 61], ⟨269, true, (176633/1000000)⟩⟩, ⟨.polynomial 19, [98, 75, 80, 14, 95, 78, 53], ⟨46, true, (44507/250000)⟩⟩, ⟨.polynomial 45, [96, 47, 86, 11, 94, 76, 62], ⟨268, true, (99501/1000000)⟩⟩, ⟨.polynomial 46, [91, 76, 25, 16, 90, 80, 53], ⟨47, true, (72643/500000)⟩⟩, ⟨.polynomial 20, [2, 49, 88, 81, 39, 78, 64], ⟨468, true, (10249/50000)⟩⟩, ⟨.polynomial 24, [95, 67, 52, 25, 19, 77, 63], ⟨678, true, (55127/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (55127/500000)⟩, ⟨468, true, (10249/50000)⟩, ⟨47, true, (72643/500000)⟩, ⟨268, true, (99501/1000000)⟩, ⟨46, true, (44507/250000)⟩, ⟨269, true, (176633/1000000)⟩, ⟨168, true, (171989/1000000)⟩, ⟨16, true, (206273/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (55127/500000)⟩, ⟨468, true, (10249/50000)⟩, ⟨47, true, (72643/500000)⟩, ⟨268, true, (99501/1000000)⟩, ⟨46, true, (44507/250000)⟩, ⟨269, true, (176633/1000000)⟩, ⟨168, true, (171989/1000000)⟩, ⟨16, true, (206273/1000000)⟩, ⟨369, true, (174651/1000000)⟩, ⟨789, true, (185493/1000000)⟩, ⟨346, true, (38857/200000)⟩, ⟨126, true, (38857/200000)⟩, ⟨36, true, (28173/250000)⟩, ⟨69, true, (12641/40000)⟩, ⟨59, true, (15121/50000)⟩, ⟨89, true, (352309/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨456, true, (8659/62500)⟩, ⟨67, true, (5201/40000)⟩, ⟨379, true, (85741/500000)⟩, ⟨37, false, (109999/200000)⟩, ⟨236, true, (26531/200000)⟩, ⟨579, true, (5821/50000)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (521091970859/2510000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 20, 21, 22, 26, 29, 31, 32, 33, 51, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 100, 101, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [50, 37, 42, 19, 49, 22, 25], ⟨479, true, (127351/1000000)⟩⟩, ⟨.polynomial 48, [13, 8, 47], ⟨13, true, (82393/200000)⟩⟩, ⟨.polynomial 26, [14, 20, 46], ⟨37, true, (335717/1000000)⟩⟩, ⟨.polynomial 28, [7, 59, 4], ⟨48, true, (59501/125000)⟩⟩, ⟨.polynomial 49, [6, 59, 3], ⟨49, true, (365637/1000000)⟩⟩, ⟨.polynomial 29, [12, 61, 11], ⟨18, true, (235631/500000)⟩⟩, ⟨.polynomial 31, [27, 57, 16], ⟨234, true, (20997/50000)⟩⟩, ⟨.polynomial 50, [28, 18, 53], ⟨123, true, (20997/50000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (20997/50000)⟩, ⟨234, true, (20997/50000)⟩, ⟨18, true, (235631/500000)⟩, ⟨49, true, (365637/1000000)⟩, ⟨48, true, (59501/125000)⟩, ⟨37, true, (335717/1000000)⟩, ⟨13, true, (82393/200000)⟩, ⟨479, true, (127351/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [29, 13, 16], ⟨239, true, (483939/1000000)⟩⟩, ⟨.polynomial 32, [60, 12, 10], ⟨248, true, (397481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [30, 54, 28, 22, 25, 34, 19], ⟨689, true, (235593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [43, 51, 68, 13, 25, 52, 50], ⟨579, true, (119369/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 48, 67, 30, 72, 20], ⟨379, true, (173103/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [43, 49, 68, 31, 72, 30, 54], ⟨457, true, (61437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [43, 3, 27, 70, 80, 68, 5], ⟨236, true, (1681/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 25, 66, 0, 31, 12, 17], ⟨67, true, (37/250)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (37/250)⟩, ⟨236, true, (1681/12500)⟩, ⟨457, true, (61437/500000)⟩, ⟨379, true, (173103/1000000)⟩, ⟨579, true, (119369/1000000)⟩, ⟨689, true, (235593/1000000)⟩, ⟨248, true, (397481/1000000)⟩, ⟨239, true, (483939/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [44, 26, 67, 1, 8, 68], ⟨126, true, (1969/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [44, 63, 0, 2, 10, 66], ⟨346, true, (1969/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [45, 64, 1, 3, 71, 68, 60], ⟨456, true, (17323/125000)⟩⟩, ⟨.polynomial 34, [19, 55], ⟨89, true, (88763/125000)⟩⟩, ⟨.polynomial 36, [78, 75, 8], ⟨59, true, (305369/1000000)⟩⟩, ⟨.polynomial 37, [5, 76, 57], ⟨69, true, (167/500)⟩⟩, ⟨.polynomial 38, [7, 73, 4], ⟨234, true, (21219/50000)⟩⟩, ⟨.polynomial 39, [8, 6, 69], ⟨123, true, (21219/50000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (21219/50000)⟩, ⟨234, true, (21219/50000)⟩, ⟨69, true, (167/500)⟩, ⟨59, true, (305369/1000000)⟩, ⟨89, true, (88763/125000)⟩, ⟨456, true, (17323/125000)⟩, ⟨346, true, (1969/10000)⟩, ⟨126, true, (1969/10000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [69, 11, 61], ⟨139, true, (359103/1000000)⟩⟩, ⟨.polynomial 0, [86, 3, 85, 81, 54], ⟨36, true, (114913/1000000)⟩⟩, ⟨.polynomial 41, [2, 77, 11, 78, 54], ⟨126, true, (197539/1000000)⟩⟩, ⟨.polynomial 42, [4, 73, 12, 76, 54], ⟨346, true, (197539/1000000)⟩⟩, ⟨.polynomial 15, [74, 8, 66, 89, 3, 84, 59], ⟨369, true, (87773/500000)⟩⟩, ⟨.polynomial 17, [35, 94, 85, 81, 23, 80, 55], ⟨16, true, (21333/100000)⟩⟩, ⟨.polynomial 18, [76, 20, 73, 82, 53, 81, 58], ⟨168, true, (87971/500000)⟩⟩, ⟨.polynomial 44, [78, 94, 26, 16, 91, 82, 66], ⟨269, true, (22527/125000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (22527/125000)⟩, ⟨168, true, (87971/500000)⟩, ⟨16, true, (21333/100000)⟩, ⟨369, true, (87773/500000)⟩, ⟨346, true, (197539/1000000)⟩, ⟨126, true, (197539/1000000)⟩, ⟨36, true, (114913/1000000)⟩, ⟨139, true, (359103/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨269, true, (22527/125000)⟩, ⟨168, true, (87971/500000)⟩, ⟨16, true, (21333/100000)⟩, ⟨369, true, (87773/500000)⟩, ⟨346, true, (197539/1000000)⟩, ⟨126, true, (197539/1000000)⟩, ⟨36, true, (114913/1000000)⟩, ⟨139, true, (359103/1000000)⟩, ⟨123, true, (21219/50000)⟩, ⟨69, true, (167/500)⟩, ⟨59, true, (305369/1000000)⟩, ⟨89, true, (88763/125000)⟩, ⟨456, true, (17323/125000)⟩, ⟨67, true, (37/250)⟩, ⟨236, true, (1681/12500)⟩, ⟨457, true, (61437/500000)⟩, ⟨379, true, (173103/1000000)⟩, ⟨579, true, (119369/1000000)⟩, ⟨48, true, (59501/125000)⟩, ⟨13, true, (82393/200000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (521091970859/2510000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 28, 30, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [63, 44, 49, 19, 61, 47, 25], ⟨46, true, (181043/1000000)⟩⟩, ⟨.polynomial 45, [62, 22, 55, 9, 61, 45, 33], ⟨268, true, (100901/1000000)⟩⟩, ⟨.polynomial 46, [59, 45, 17, 21, 58, 49, 25], ⟨47, true, (74203/500000)⟩⟩, ⟨.polynomial 20, [2, 24, 57, 50, 21, 47, 35], ⟨468, true, (105109/500000)⟩⟩, ⟨.polynomial 52, [58, 11, 15, 48, 13, 25, 36], ⟨689, true, (241141/1000000)⟩⟩, ⟨.polynomial 24, [64, 39, 27, 18, 16, 47, 36], ⟨678, true, (3549/31250)⟩⟩, ⟨.polynomial 47, [54, 41, 46, 22, 53, 23, 29], ⟨479, true, (129817/1000000)⟩⟩, ⟨.polynomial 48, [13, 9, 51], ⟨13, true, (421243/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (421243/1000000)⟩, ⟨479, true, (129817/1000000)⟩, ⟨678, true, (3549/31250)⟩, ⟨689, true, (241141/1000000)⟩, ⟨468, true, (105109/500000)⟩, ⟨47, true, (74203/500000)⟩, ⟨268, true, (100901/1000000)⟩, ⟨46, true, (181043/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [14, 21, 50], ⟨37, true, (355913/1000000)⟩⟩, ⟨.polynomial 28, [8, 63, 5], ⟨48, true, (484261/1000000)⟩⟩, ⟨.polynomial 49, [7, 63, 3], ⟨49, true, (371223/1000000)⟩⟩, ⟨.polynomial 29, [13, 65, 12], ⟨18, true, (15071/31250)⟩⟩, ⟨.polynomial 31, [26, 61, 16], ⟨234, true, (425019/1000000)⟩⟩, ⟨.polynomial 50, [27, 18, 57], ⟨123, true, (425019/1000000)⟩⟩, ⟨.polynomial 51, [28, 14, 17], ⟨239, true, (245121/500000)⟩⟩, ⟨.polynomial 32, [64, 13, 11], ⟨248, true, (404119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (404119/1000000)⟩, ⟨239, true, (245121/500000)⟩, ⟨123, true, (425019/1000000)⟩, ⟨234, true, (425019/1000000)⟩, ⟨18, true, (15071/31250)⟩, ⟨49, true, (371223/1000000)⟩, ⟨48, true, (484261/1000000)⟩, ⟨37, true, (355913/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [46, 54, 71, 13, 26, 55, 53], ⟨579, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [45, 51, 70, 30, 75, 20], ⟨379, true, (86641/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [46, 52, 71, 31, 75, 30, 57], ⟨457, true, (61441/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 14, 28, 73, 83, 71, 4], ⟨236, true, (135149/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 24, 69, 0, 40, 11, 17], ⟨67, true, (151593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [47, 25, 70, 1, 7, 71], ⟨126, true, (19831/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [47, 66, 0, 2, 9, 69], ⟨346, true, (19831/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 67, 1, 3, 74, 71, 63], ⟨456, true, (138599/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (138599/1000000)⟩, ⟨346, true, (19831/100000)⟩, ⟨126, true, (19831/100000)⟩, ⟨67, true, (151593/1000000)⟩, ⟨236, true, (135149/1000000)⟩, ⟨457, true, (61441/500000)⟩, ⟨379, true, (86641/500000)⟩, ⟨579, true, (5987/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [18, 58], ⟨89, true, (356709/500000)⟩⟩, ⟨.polynomial 36, [81, 78, 8], ⟨59, true, (15287/50000)⟩⟩, ⟨.polynomial 37, [5, 79, 60], ⟨69, true, (337593/1000000)⟩⟩, ⟨.polynomial 38, [7, 76, 4], ⟨234, true, (426459/1000000)⟩⟩, ⟨.polynomial 39, [8, 6, 72], ⟨123, true, (426459/1000000)⟩⟩, ⟨.polynomial 40, [72, 11, 64], ⟨139, true, (179641/500000)⟩⟩, ⟨.polynomial 0, [89, 3, 88, 84, 57], ⟨36, true, (115357/1000000)⟩⟩, ⟨.polynomial 41, [2, 80, 11, 81, 57], ⟨126, true, (198517/1000000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (198517/1000000)⟩, ⟨36, true, (115357/1000000)⟩, ⟨139, true, (179641/500000)⟩, ⟨123, true, (426459/1000000)⟩, ⟨234, true, (426459/1000000)⟩, ⟨69, true, (337593/1000000)⟩, ⟨59, true, (15287/50000)⟩, ⟨89, true, (356709/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨126, true, (198517/1000000)⟩, ⟨36, true, (115357/1000000)⟩, ⟨139, true, (179641/500000)⟩, ⟨123, true, (426459/1000000)⟩, ⟨234, true, (426459/1000000)⟩, ⟨69, true, (337593/1000000)⟩, ⟨59, true, (15287/50000)⟩, ⟨89, true, (356709/500000)⟩, ⟨456, true, (138599/1000000)⟩, ⟨67, true, (151593/1000000)⟩, ⟨236, true, (135149/1000000)⟩, ⟨457, true, (61441/500000)⟩, ⟨379, true, (86641/500000)⟩, ⟨579, true, (5987/50000)⟩, ⟨248, true, (404119/1000000)⟩, ⟨18, true, (15071/31250)⟩, ⟨49, true, (371223/1000000)⟩, ⟨48, true, (484261/1000000)⟩, ⟨13, true, (421243/1000000)⟩, ⟨168, true, (87971/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (521091970859/2510000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 33, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [4, 44, 10, 47, 25], ⟨346, true, (198517/1000000)⟩⟩, ⟨.polynomial 15, [45, 8, 37, 60, 3, 55, 30], ⟨369, true, (87993/500000)⟩⟩, ⟨.polynomial 17, [21, 65, 56, 52, 17, 51, 26], ⟨16, true, (216083/1000000)⟩⟩, ⟨.polynomial 18, [47, 17, 44, 53, 24, 52, 29], ⟨168, true, (2764/15625)⟩⟩, ⟨.polynomial 44, [49, 65, 20, 14, 62, 53, 37], ⟨269, true, (90731/500000)⟩⟩, ⟨.polynomial 19, [68, 49, 54, 23, 66, 52, 30], ⟨46, true, (22797/125000)⟩⟩, ⟨.polynomial 45, [67, 27, 60, 9, 66, 50, 38], ⟨268, true, (253/2500)⟩⟩, ⟨.polynomial 46, [64, 50, 18, 25, 63, 54, 30], ⟨47, true, (14971/100000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (14971/100000)⟩, ⟨268, true, (253/2500)⟩, ⟨46, true, (22797/125000)⟩, ⟨269, true, (90731/500000)⟩, ⟨168, true, (2764/15625)⟩, ⟨16, true, (216083/1000000)⟩, ⟨369, true, (87993/500000)⟩, ⟨346, true, (198517/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [2, 29, 62, 55, 25, 52, 40], ⟨468, true, (211753/1000000)⟩⟩, ⟨.polynomial 52, [63, 11, 16, 53, 14, 30, 41], ⟨689, true, (48517/200000)⟩⟩, ⟨.polynomial 24, [69, 44, 32, 19, 17, 52, 41], ⟨678, true, (57239/500000)⟩⟩, ⟨.polynomial 47, [59, 46, 51, 23, 58, 24, 34], ⟨479, true, (130123/1000000)⟩⟩, ⟨.polynomial 48, [13, 9, 56], ⟨13, true, (10611/25000)⟩⟩, ⟨.polynomial 26, [14, 22, 55], ⟨37, true, (7199/20000)⟩⟩, ⟨.polynomial 28, [8, 68, 5], ⟨48, true, (487129/1000000)⟩⟩, ⟨.polynomial 49, [7, 68, 3], ⟨49, true, (372833/1000000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (372833/1000000)⟩, ⟨48, true, (487129/1000000)⟩, ⟨37, true, (7199/20000)⟩, ⟨13, true, (10611/25000)⟩, ⟨479, true, (130123/1000000)⟩, ⟨678, true, (57239/500000)⟩, ⟨689, true, (48517/200000)⟩, ⟨468, true, (211753/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [13, 70, 12], ⟨18, true, (485979/1000000)⟩⟩, ⟨.polynomial 31, [27, 66, 16], ⟨234, true, (213333/500000)⟩⟩, ⟨.polynomial 50, [28, 18, 62], ⟨123, true, (213333/500000)⟩⟩, ⟨.polynomial 51, [29, 14, 17], ⟨239, true, (492597/1000000)⟩⟩, ⟨.polynomial 32, [69, 13, 11], ⟨248, true, (405953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [51, 59, 76, 13, 27, 60, 58], ⟨579, true, (119787/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [50, 56, 75, 31, 80, 20], ⟨379, true, (17337/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [51, 57, 76, 32, 80, 31, 62], ⟨457, true, (24577/200000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (24577/200000)⟩, ⟨379, true, (17337/100000)⟩, ⟨579, true, (119787/1000000)⟩, ⟨248, true, (405953/1000000)⟩, ⟨239, true, (492597/1000000)⟩, ⟨123, true, (213333/500000)⟩, ⟨234, true, (213333/500000)⟩, ⟨18, true, (485979/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 14, 29, 78, 88, 76, 4], ⟨236, true, (135399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 24, 74, 0, 45, 11, 17], ⟨67, true, (76231/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [52, 25, 75, 1, 7, 76], ⟨126, true, (497/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [52, 71, 0, 2, 9, 74], ⟨346, true, (497/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [53, 72, 1, 3, 79, 76, 68], ⟨456, true, (27721/200000)⟩⟩, ⟨.polynomial 34, [18, 63], ⟨89, true, (89291/125000)⟩⟩, ⟨.polynomial 36, [86, 83, 8], ⟨59, true, (305787/1000000)⟩⟩, ⟨.polynomial 37, [5, 84, 65], ⟨69, true, (169231/500000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (169231/500000)⟩, ⟨59, true, (305787/1000000)⟩, ⟨89, true, (89291/125000)⟩, ⟨456, true, (27721/200000)⟩, ⟨346, true, (497/2500)⟩, ⟨126, true, (497/2500)⟩, ⟨67, true, (76231/500000)⟩, ⟨236, true, (135399/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨69, true, (169231/500000)⟩, ⟨59, true, (305787/1000000)⟩, ⟨89, true, (89291/125000)⟩, ⟨456, true, (27721/200000)⟩, ⟨346, true, (497/2500)⟩, ⟨126, true, (497/2500)⟩, ⟨67, true, (76231/500000)⟩, ⟨236, true, (135399/1000000)⟩, ⟨457, true, (24577/200000)⟩, ⟨379, true, (17337/100000)⟩, ⟨579, true, (119787/1000000)⟩, ⟨248, true, (405953/1000000)⟩, ⟨18, true, (485979/1000000)⟩, ⟨49, true, (372833/1000000)⟩, ⟨48, true, (487129/1000000)⟩, ⟨13, true, (10611/25000)⟩, ⟨168, true, (2764/15625)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨14, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 19, 28, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [7, 46, 4], ⟨234, true, (427199/1000000)⟩⟩, ⟨.polynomial 39, [8, 6, 42], ⟨123, true, (427199/1000000)⟩⟩, ⟨.polynomial 40, [42, 11, 34], ⟨139, true, (35937/100000)⟩⟩, ⟨.polynomial 0, [58, 3, 57, 53, 27], ⟨36, true, (14433/125000)⟩⟩, ⟨.polynomial 41, [2, 50, 11, 51, 27], ⟨126, true, (198877/1000000)⟩⟩, ⟨.polynomial 42, [4, 46, 12, 49, 27], ⟨346, true, (198877/1000000)⟩⟩, ⟨.polynomial 15, [47, 8, 39, 61, 3, 56, 32], ⟨369, true, (11007/62500)⟩⟩, ⟨.polynomial 17, [23, 66, 57, 54, 19, 53, 28], ⟨16, true, (216899/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (216899/1000000)⟩, ⟨369, true, (11007/62500)⟩, ⟨346, true, (198877/1000000)⟩, ⟨126, true, (198877/1000000)⟩, ⟨36, true, (14433/125000)⟩, ⟨139, true, (35937/100000)⟩, ⟨123, true, (427199/1000000)⟩, ⟨234, true, (427199/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [49, 19, 46, 55, 26, 54, 31], ⟨168, true, (4429/25000)⟩⟩, ⟨.polynomial 44, [51, 66, 22, 16, 63, 55, 39], ⟨269, true, (181849/1000000)⟩⟩, ⟨.polynomial 19, [69, 51, 56, 25, 67, 54, 32], ⟨46, true, (45709/250000)⟩⟩, ⟨.polynomial 45, [68, 29, 61, 9, 67, 52, 40], ⟨268, true, (50653/500000)⟩⟩, ⟨.polynomial 46, [65, 52, 20, 27, 64, 56, 32], ⟨47, true, (1877/12500)⟩⟩, ⟨.polynomial 20, [2, 31, 63, 57, 27, 54, 42], ⟨468, true, (106143/500000)⟩⟩, ⟨.polynomial 52, [64, 11, 16, 55, 14, 32, 43], ⟨689, true, (60739/250000)⟩⟩, ⟨.polynomial 24, [70, 46, 34, 21, 17, 54, 43], ⟨678, true, (114711/1000000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (114711/1000000)⟩, ⟨689, true, (60739/250000)⟩, ⟨468, true, (106143/500000)⟩, ⟨47, true, (1877/12500)⟩, ⟨268, true, (50653/500000)⟩, ⟨46, true, (45709/250000)⟩, ⟨269, true, (181849/1000000)⟩, ⟨168, true, (4429/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 47, [61, 48, 53, 25, 60, 26, 36], ⟨479, true, (32543/250000)⟩⟩, ⟨.polynomial 48, [13, 9, 58], ⟨13, true, (425363/1000000)⟩⟩, ⟨.polynomial 26, [14, 24, 57], ⟨37, true, (180463/500000)⟩⟩, ⟨.polynomial 28, [8, 69, 5], ⟨48, true, (244061/500000)⟩⟩, ⟨.polynomial 49, [7, 69, 3], ⟨49, true, (93333/250000)⟩⟩, ⟨.polynomial 29, [13, 71, 12], ⟨18, true, (487059/1000000)⟩⟩, ⟨.polynomial 31, [29, 68, 16], ⟨234, true, (106819/250000)⟩⟩, ⟨.polynomial 50, [30, 18, 64], ⟨123, true, (106819/250000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (106819/250000)⟩, ⟨234, true, (106819/250000)⟩, ⟨18, true, (487059/1000000)⟩, ⟨49, true, (93333/250000)⟩, ⟨48, true, (244061/500000)⟩, ⟨37, true, (180463/500000)⟩, ⟨13, true, (425363/1000000)⟩, ⟨479, true, (32543/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [31, 14, 17], ⟨239, true, (6167/12500)⟩⟩, ⟨.polynomial 32, [71, 13, 11], ⟨248, true, (6353/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 61, 77, 13, 27, 62, 60], ⟨579, true, (119793/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [52, 58, 76, 33, 81, 20], ⟨379, true, (34679/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 59, 77, 34, 81, 31, 64], ⟨457, true, (61443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 14, 29, 79, 89, 77, 4], ⟨236, true, (3387/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 24, 76, 0, 47, 11, 17], ⟨67, true, (76351/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [54, 25, 77, 1, 7, 78], ⟨126, true, (19897/100000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (19897/100000)⟩, ⟨67, true, (76351/500000)⟩, ⟨236, true, (3387/25000)⟩, ⟨457, true, (61443/500000)⟩, ⟨379, true, (34679/200000)⟩, ⟨579, true, (119793/1000000)⟩, ⟨248, true, (6353/15625)⟩, ⟨239, true, (6167/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨126, true, (19897/100000)⟩, ⟨67, true, (76351/500000)⟩, ⟨236, true, (3387/25000)⟩, ⟨457, true, (61443/500000)⟩, ⟨379, true, (34679/200000)⟩, ⟨579, true, (119793/1000000)⟩, ⟨248, true, (6353/15625)⟩, ⟨234, true, (106819/250000)⟩, ⟨18, true, (487059/1000000)⟩, ⟨49, true, (93333/250000)⟩, ⟨48, true, (244061/500000)⟩, ⟨13, true, (425363/1000000)⟩, ⟨678, true, (114711/1000000)⟩, ⟨168, true, (4429/25000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (1379/10000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 16, 23, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [19, 36, 0, 2, 7, 39], ⟨346, true, (19897/100000)⟩⟩, ⟨.polynomial 34, [13, 28], ⟨89, true, (714561/1000000)⟩⟩, ⟨.polynomial 36, [48, 46, 7], ⟨59, true, (305793/1000000)⟩⟩, ⟨.polynomial 37, [4, 47, 30], ⟨69, true, (169351/500000)⟩⟩, ⟨.polynomial 38, [6, 45, 3], ⟨234, true, (8549/20000)⟩⟩, ⟨.polynomial 39, [7, 5, 41], ⟨123, true, (8549/20000)⟩⟩, ⟨.polynomial 40, [41, 10, 34], ⟨139, true, (71879/200000)⟩⟩, ⟨.polynomial 0, [56, 3, 55, 52, 28], ⟨36, true, (57747/500000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (57747/500000)⟩, ⟨139, true, (71879/200000)⟩, ⟨123, true, (8549/20000)⟩, ⟨234, true, (8549/20000)⟩, ⟨69, true, (169351/500000)⟩, ⟨59, true, (305793/1000000)⟩, ⟨89, true, (714561/1000000)⟩, ⟨346, true, (19897/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [2, 49, 10, 50, 28], ⟨126, true, (39799/200000)⟩⟩, ⟨.polynomial 42, [4, 45, 11, 48, 28], ⟨346, true, (39799/200000)⟩⟩, ⟨.polynomial 15, [46, 8, 39, 59, 3, 55, 33], ⟨369, true, (11009/62500)⟩⟩, ⟨.polynomial 17, [24, 64, 56, 53, 19, 52, 29], ⟨16, true, (217133/1000000)⟩⟩, ⟨.polynomial 18, [48, 18, 45, 54, 27, 53, 32], ⟨168, true, (44313/250000)⟩⟩, ⟨.polynomial 44, [50, 64, 22, 15, 61, 54, 39], ⟨269, true, (181971/1000000)⟩⟩, ⟨.polynomial 19, [67, 50, 55, 25, 65, 53, 33], ⟨46, true, (22871/125000)⟩⟩, ⟨.polynomial 45, [66, 30, 60, 9, 65, 51, 40], ⟨268, true, (50671/500000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (50671/500000)⟩, ⟨46, true, (22871/125000)⟩, ⟨269, true, (181971/1000000)⟩, ⟨168, true, (44313/250000)⟩, ⟨16, true, (217133/1000000)⟩, ⟨369, true, (11009/62500)⟩, ⟨346, true, (39799/200000)⟩, ⟨126, true, (39799/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [63, 51, 19, 27, 62, 55, 33], ⟨47, true, (15029/100000)⟩⟩, ⟨.polynomial 20, [2, 32, 62, 56, 27, 53, 42], ⟨468, true, (212463/1000000)⟩⟩, ⟨.polynomial 52, [63, 11, 16, 54, 14, 33, 43], ⟨689, true, (15191/62500)⟩⟩, ⟨.polynomial 24, [68, 46, 35, 20, 17, 53, 43], ⟨678, true, (114773/1000000)⟩⟩, ⟨.polynomial 47, [60, 48, 52, 24, 59, 25, 37], ⟨479, true, (130181/1000000)⟩⟩, ⟨.polynomial 48, [13, 9, 57], ⟨13, true, (425627/1000000)⟩⟩, ⟨.polynomial 26, [14, 23, 56], ⟨37, true, (90299/250000)⟩⟩, ⟨.polynomial 28, [8, 68, 5], ⟨48, true, (488431/1000000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (488431/1000000)⟩, ⟨37, true, (90299/250000)⟩, ⟨13, true, (425627/1000000)⟩, ⟨479, true, (130181/1000000)⟩, ⟨678, true, (114773/1000000)⟩, ⟨689, true, (15191/62500)⟩, ⟨468, true, (212463/1000000)⟩, ⟨47, true, (15029/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [7, 68, 3], ⟨49, true, (373471/1000000)⟩⟩, ⟨.polynomial 29, [13, 70, 12], ⟨18, true, (97477/200000)⟩⟩, ⟨.polynomial 31, [28, 67, 16], ⟨234, true, (17099/40000)⟩⟩, ⟨.polynomial 50, [29, 18, 63], ⟨123, true, (17099/40000)⟩⟩, ⟨.polynomial 51, [30, 14, 17], ⟨239, true, (98719/200000)⟩⟩, ⟨.polynomial 32, [70, 13, 11], ⟨248, true, (81361/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [52, 57, 74, 31, 78, 19], ⟨379, true, (173401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 12, 27, 76, 85, 74, 2], ⟨236, true, (8469/62500)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (8469/62500)⟩, ⟨379, true, (173401/1000000)⟩, ⟨248, true, (81361/200000)⟩, ⟨239, true, (98719/200000)⟩, ⟨123, true, (17099/40000)⟩, ⟨234, true, (17099/40000)⟩, ⟨18, true, (97477/200000)⟩, ⟨49, true, (373471/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 22, 73, 0, 46, 9, 15], ⟨67, true, (15277/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [53, 23, 74, 1, 5, 75], ⟨126, true, (199023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [53, 70, 0, 2, 7, 73], ⟨346, true, (199023/1000000)⟩⟩, ⟨.polynomial 34, [15, 62], ⟨89, true, (714623/1000000)⟩⟩, ⟨.polynomial 37, [3, 80, 63], ⟨69, true, (33877/100000)⟩⟩, ⟨.polynomial 38, [5, 78, 2], ⟨234, true, (427527/1000000)⟩⟩, ⟨.polynomial 39, [6, 4, 74], ⟨123, true, (427527/1000000)⟩⟩, ⟨.polynomial 40, [74, 8, 67], ⟨139, true, (359401/1000000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (359401/1000000)⟩, ⟨123, true, (427527/1000000)⟩, ⟨234, true, (427527/1000000)⟩, ⟨69, true, (33877/100000)⟩, ⟨89, true, (714623/1000000)⟩, ⟨346, true, (199023/1000000)⟩, ⟨126, true, (199023/1000000)⟩, ⟨67, true, (15277/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨139, true, (359401/1000000)⟩, ⟨123, true, (427527/1000000)⟩, ⟨234, true, (427527/1000000)⟩, ⟨69, true, (33877/100000)⟩, ⟨89, true, (714623/1000000)⟩, ⟨67, true, (15277/100000)⟩, ⟨236, true, (8469/62500)⟩, ⟨248, true, (81361/200000)⟩, ⟨18, true, (97477/200000)⟩, ⟨49, true, (373471/1000000)⟩, ⟨48, true, (488431/1000000)⟩, ⟨13, true, (425627/1000000)⟩, ⟨479, true, (130181/1000000)⟩, ⟨168, true, (44313/250000)⟩, ⟨59, true, (305793/1000000)⟩, ⟨457, true, (61443/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (1464215282319/3137500000000)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 7, 8, 10, 14, 15, 16, 18, 19, 27, 37, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [49, 3, 48, 45, 23], ⟨36, true, (57751/500000)⟩⟩, ⟨.polynomial 41, [2, 42, 7, 43, 23], ⟨126, true, (199031/1000000)⟩⟩, ⟨.polynomial 42, [4, 39, 8, 42, 23], ⟨346, true, (199031/1000000)⟩⟩, ⟨.polynomial 15, [40, 7, 34, 52, 3, 48, 28], ⟨369, true, (176153/1000000)⟩⟩, ⟨.polynomial 17, [17, 57, 49, 46, 12, 45, 24], ⟨16, true, (217207/1000000)⟩⟩, ⟨.polynomial 18, [42, 12, 39, 47, 22, 46, 27], ⟨168, true, (88641/500000)⟩⟩, ⟨.polynomial 44, [44, 57, 15, 12, 54, 47, 34], ⟨269, true, (36401/200000)⟩⟩, ⟨.polynomial 19, [60, 44, 48, 18, 58, 47, 28], ⟨46, true, (91503/500000)⟩⟩]
def state30 : List Endpoint := [⟨46, true, (91503/500000)⟩, ⟨269, true, (36401/200000)⟩, ⟨168, true, (88641/500000)⟩, ⟨16, true, (217207/1000000)⟩, ⟨369, true, (176153/1000000)⟩, ⟨346, true, (199031/1000000)⟩, ⟨126, true, (199031/1000000)⟩, ⟨36, true, (57751/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [59, 25, 53, 9, 58, 45, 35], ⟨268, true, (101353/1000000)⟩⟩, ⟨.polynomial 46, [56, 45, 24, 20, 55, 49, 28], ⟨47, true, (150327/1000000)⟩⟩, ⟨.polynomial 20, [2, 27, 55, 50, 20, 47, 37], ⟨468, true, (106259/500000)⟩⟩, ⟨.polynomial 52, [56, 11, 15, 48, 14, 28, 38], ⟨689, true, (243083/1000000)⟩⟩, ⟨.polynomial 24, [61, 41, 30, 17, 16, 47, 38], ⟨678, true, (11479/100000)⟩⟩, ⟨.polynomial 48, [12, 8, 50], ⟨13, true, (425709/1000000)⟩⟩, ⟨.polynomial 26, [13, 19, 49], ⟨37, true, (45159/125000)⟩⟩, ⟨.polynomial 28, [7, 60, 4], ⟨48, true, (122131/250000)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (122131/250000)⟩, ⟨37, true, (45159/125000)⟩, ⟨13, true, (425709/1000000)⟩, ⟨678, true, (11479/100000)⟩, ⟨689, true, (243083/1000000)⟩, ⟨468, true, (106259/500000)⟩, ⟨47, true, (150327/1000000)⟩, ⟨268, true, (101353/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [6, 60, 28], ⟨49, true, (93377/250000)⟩⟩, ⟨.polynomial 29, [12, 62, 11], ⟨18, true, (487489/1000000)⟩⟩, ⟨.polynomial 31, [24, 59, 15], ⟨234, true, (85507/200000)⟩⟩, ⟨.polynomial 50, [25, 17, 56], ⟨123, true, (85507/200000)⟩⟩, ⟨.polynomial 51, [26, 13, 16], ⟨239, true, (246831/500000)⟩⟩, ⟨.polynomial 32, [62, 12, 10], ⟨248, true, (406871/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [46, 51, 66, 27, 70, 18], ⟨379, true, (173403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 11, 26, 68, 77, 66, 2], ⟨236, true, (16939/125000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (16939/125000)⟩, ⟨379, true, (173403/1000000)⟩, ⟨248, true, (406871/1000000)⟩, ⟨239, true, (246831/500000)⟩, ⟨123, true, (85507/200000)⟩, ⟨234, true, (85507/200000)⟩, ⟨18, true, (487489/1000000)⟩, ⟨49, true, (93377/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 21, 65, 0, 40, 9, 14], ⟨67, true, (152789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [47, 22, 66, 1, 5, 67], ⟨126, true, (622/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [47, 63, 0, 2, 7, 66], ⟨346, true, (622/3125)⟩⟩, ⟨.polynomial 34, [14, 56], ⟨89, true, (8933/12500)⟩⟩, ⟨.polynomial 37, [3, 72, 57], ⟨69, true, (338789/1000000)⟩⟩, ⟨.polynomial 38, [5, 70, 2], ⟨234, true, (13361/31250)⟩⟩, ⟨.polynomial 39, [6, 4, 67], ⟨123, true, (13361/31250)⟩⟩, ⟨.polynomial 40, [67, 8, 61], ⟨139, true, (359403/1000000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (359403/1000000)⟩, ⟨123, true, (13361/31250)⟩, ⟨234, true, (13361/31250)⟩, ⟨69, true, (338789/1000000)⟩, ⟨89, true, (8933/12500)⟩, ⟨346, true, (622/3125)⟩, ⟨126, true, (622/3125)⟩, ⟨67, true, (152789/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨139, true, (359403/1000000)⟩, ⟨123, true, (13361/31250)⟩, ⟨234, true, (13361/31250)⟩, ⟨69, true, (338789/1000000)⟩, ⟨89, true, (8933/12500)⟩, ⟨67, true, (152789/1000000)⟩, ⟨236, true, (16939/125000)⟩, ⟨248, true, (406871/1000000)⟩, ⟨18, true, (487489/1000000)⟩, ⟨49, true, (93377/250000)⟩, ⟨48, true, (122131/250000)⟩, ⟨13, true, (425709/1000000)⟩, ⟨168, true, (88641/500000)⟩, ⟨59, true, (305793/1000000)⟩, ⟨457, true, (61443/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨123, false, (812079173453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (1853871/2510000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨13, false, (20392581/31500500)⟩, ⟨34, false, (201460693/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (41745442787297/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 7, 8, 10, 14, 15, 16, 18, 26, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [46, 3, 45, 42, 22], ⟨36, true, (23101/200000)⟩⟩, ⟨.polynomial 41, [2, 39, 7, 40, 22], ⟨126, true, (99521/500000)⟩⟩, ⟨.polynomial 42, [4, 36, 8, 39, 22], ⟨346, true, (99521/500000)⟩⟩, ⟨.polynomial 15, [37, 7, 31, 49, 3, 45, 26], ⟨369, true, (35231/200000)⟩⟩, ⟨.polynomial 17, [16, 54, 46, 43, 12, 42, 23], ⟨16, true, (217231/1000000)⟩⟩, ⟨.polynomial 18, [39, 12, 36, 44, 21, 43, 26], ⟨168, true, (44323/250000)⟩⟩, ⟨.polynomial 44, [41, 54, 15, 12, 51, 44, 32], ⟨269, true, (36403/200000)⟩⟩, ⟨.polynomial 19, [57, 41, 45, 18, 55, 44, 27], ⟨46, true, (91509/500000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (91509/500000)⟩, ⟨269, true, (36403/200000)⟩, ⟨168, true, (44323/250000)⟩, ⟨16, true, (217231/1000000)⟩, ⟨369, true, (35231/200000)⟩, ⟨346, true, (99521/500000)⟩, ⟨126, true, (99521/500000)⟩, ⟨36, true, (23101/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [56, 24, 50, 9, 55, 42, 33], ⟨268, true, (101357/1000000)⟩⟩, ⟨.polynomial 46, [53, 42, 23, 20, 52, 46, 27], ⟨47, true, (75169/500000)⟩⟩, ⟨.polynomial 20, [2, 26, 52, 47, 20, 44, 35], ⟨468, true, (106267/500000)⟩⟩, ⟨.polynomial 52, [53, 11, 15, 45, 14, 27, 36], ⟨689, true, (243091/1000000)⟩⟩, ⟨.polynomial 24, [58, 39, 29, 17, 16, 44, 36], ⟨678, true, (22959/200000)⟩⟩, ⟨.polynomial 48, [12, 8, 47], ⟨13, true, (53217/125000)⟩⟩, ⟨.polynomial 26, [13, 19, 46], ⟨37, true, (180647/500000)⟩⟩, ⟨.polynomial 29, [10, 57, 9], ⟨18, true, (487523/1000000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (487523/1000000)⟩, ⟨37, true, (180647/500000)⟩, ⟨13, true, (53217/125000)⟩, ⟨678, true, (22959/200000)⟩, ⟨689, true, (243091/1000000)⟩, ⟨468, true, (106267/500000)⟩, ⟨47, true, (75169/500000)⟩, ⟨268, true, (101357/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [22, 54, 13], ⟨234, true, (213777/500000)⟩⟩, ⟨.polynomial 50, [23, 15, 51], ⟨123, true, (213777/500000)⟩⟩, ⟨.polynomial 51, [24, 11, 14], ⟨239, true, (246841/500000)⟩⟩, ⟨.polynomial 32, [57, 10, 8], ⟨248, true, (406891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 8, 23, 62, 71, 60, 1], ⟨236, true, (67757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 18, 59, 0, 36, 6, 11], ⟨67, true, (76397/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [43, 19, 60, 1, 4, 61], ⟨126, true, (39809/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, false⟩, [43, 57, 0, 2, 6, 60], ⟨346, true, (39809/200000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (39809/200000)⟩, ⟨126, true, (39809/200000)⟩, ⟨67, true, (76397/500000)⟩, ⟨236, true, (67757/500000)⟩, ⟨248, true, (406891/1000000)⟩, ⟨239, true, (246841/500000)⟩, ⟨123, true, (213777/500000)⟩, ⟨234, true, (213777/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨346, true, (39809/200000)⟩, ⟨67, true, (76397/500000)⟩, ⟨236, true, (67757/500000)⟩, ⟨248, true, (406891/1000000)⟩, ⟨18, true, (487523/1000000)⟩, ⟨13, true, (53217/125000)⟩, ⟨678, true, (22959/200000)⟩, ⟨168, true, (44323/250000)⟩, ⟨36, true, (23101/200000)⟩, ⟨59, true, (305793/1000000)⟩, ⟨457, true, (61443/500000)⟩, ⟨27, true, (1676/15625)⟩, ⟨138, true, (84839/500000)⟩, ⟨389, true, (125303/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (810221343453/1255000000000)⟩, ⟨234, false, (812079173453/1255000000000)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (49539307/251000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11965302114949/62750000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 2, 3, 4, 8, 10, 11, 18, 23, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [6, 19], ⟨89, true, (142929/200000)⟩⟩, ⟨.polynomial 53, [9, 2, 25], ⟨37, true, (361299/1000000)⟩⟩, ⟨.polynomial 17, [9, 41, 35, 32, 6, 31, 17], ⟨16, true, (217239/1000000)⟩⟩, ⟨.polynomial 18, [29, 6, 26, 33, 15, 32, 19], ⟨168, true, (35459/200000)⟩⟩, ⟨.polynomial 46, [39, 29, 14, 9, 38, 32, 18], ⟨47, true, (75171/500000)⟩⟩, ⟨.polynomial 24, [42, 24, 18, 6, 4, 29, 23], ⟨678, true, (28699/250000)⟩⟩, ⟨.polynomial 29, [3, 39, 2], ⟨18, true, (243767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [23, 7, 36, 9, 18, 5, 2], ⟨67, true, (38199/250000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (38199/250000)⟩, ⟨18, true, (243767/500000)⟩, ⟨678, true, (28699/250000)⟩, ⟨47, true, (75171/500000)⟩, ⟨168, true, (35459/200000)⟩, ⟨16, true, (217239/1000000)⟩, ⟨37, true, (361299/1000000)⟩, ⟨89, true, (142929/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [0, 40, 27], ⟨69, true, (84699/250000)⟩⟩, ⟨.polynomial 54, [1, 42, 3], ⟨78, true, (22537/62500)⟩⟩, ⟨.polynomial 0, [47, 1, 46, 43, 27], ⟨36, true, (57753/500000)⟩⟩, ⟨.polynomial 17, [7, 50, 44, 41, 4, 40, 26], ⟨16, true, (217241/1000000)⟩⟩, ⟨.polynomial 48, [1, 0, 38], ⟨13, true, (425747/1000000)⟩⟩, ⟨.polynomial 26, [2, 5, 37], ⟨37, true, (180651/500000)⟩⟩, ⟨.polynomial 29, [2, 47, 10], ⟨18, true, (30471/62500)⟩⟩]
def state38 : List Endpoint := [⟨18, true, (30471/62500)⟩, ⟨37, true, (180651/500000)⟩, ⟨13, true, (425747/1000000)⟩, ⟨16, true, (217241/1000000)⟩, ⟨36, true, (57753/500000)⟩, ⟨78, true, (22537/62500)⟩, ⟨69, true, (84699/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-425747/1000000),[])]
def factor4 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-30471/62500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305793/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-180651/500000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-22537/62500),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (425747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((425747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (30471/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((30471/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (180651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((180651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (22537/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((22537/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124593/1000000),(319257/1000000)), ((126919/1000000),(48689/200000)), ((376969/500000),(218299/250000)), ((135747/200000),(857341/1000000)), ((135747/200000),(218299/250000)), ((135747/200000),(857341/1000000)), ((114129/250000),(271803/500000)), ((43497/200000),(151529/500000)), ((190479/1000000),(13071/31250)), ((121269/250000),(191251/250000)), ((44763/50000),1), ((124593/1000000),(316737/1000000)), ((55323/250000),(524579/1000000)), ((53883/62500),1)]

def box0 : Box := [((1936/15625),(93641/250000)), ((62991/500000),(266629/1000000)), ((733371/1000000),(27313/31250)), ((328507/500000),(8621/10000)), ((328507/500000),(220/251)), ((328507/500000),(8621/10000)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((88599/500000),(213557/500000)), ((115879/250000),(156699/200000)), ((175409/200000),1), ((24783/200000),(365079/1000000)), ((12631/62500),(263727/500000)), ((168203/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(1936/15625)⟩, ⟨1,1,true,(62991/500000)⟩, ⟨2,13,true,(168203/200000)⟩, ⟨3,0,false,(188181/500000)⟩, ⟨4,0,false,(93641/250000)⟩, ⟨5,12,false,(263727/500000)⟩, ⟨6,11,true,(24783/200000)⟩, ⟨7,2,false,(27313/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1936/15625),(93641/250000)), ((62991/500000),(266629/1000000)), ((11559/15625),(27313/31250)), ((328507/500000),(8621/10000)), ((328507/500000),(220/251)), ((131913/200000),(8621/10000)), ((89223/200000),(546643/1000000)), ((43301/200000),(157831/500000)), ((88599/500000),(84379/200000)), ((115879/250000),(7691/10000)), ((879571/1000000),1), ((24783/200000),(365079/1000000)), ((12631/62500),(263727/500000)), ((842201/1000000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(879571/1000000)⟩, ⟨8,13,true,(842201/1000000)⟩, ⟨9,2,true,(11559/15625)⟩, ⟨9,5,true,(131913/200000)⟩, ⟨9,6,false,(546643/1000000)⟩, ⟨9,7,false,(157831/500000)⟩, ⟨10,8,false,(84379/200000)⟩, ⟨11,9,false,(7691/10000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((1936/15625),(351157/1000000)), ((62991/500000),(125043/500000)), ((11559/15625),(27313/31250)), ((134351/200000),(8621/10000)), ((328507/500000),(220/251)), ((131913/200000),(8621/10000)), ((113441/250000),(546643/1000000)), ((54227/250000),(7713/25000)), ((22291/125000),(84379/200000)), ((115879/250000),(7691/10000)), ((879571/1000000),1), ((24783/200000),(172639/500000)), ((12631/62500),(263727/500000)), ((842201/1000000),1)]
def cutGroup2 : List Cut := [⟨12,0,false,(351157/1000000)⟩, ⟨12,7,true,(54227/250000)⟩, ⟨12,11,false,(172639/500000)⟩, ⟨13,8,true,(22291/125000)⟩, ⟨14,1,false,(125043/500000)⟩, ⟨14,3,true,(134351/200000)⟩, ⟨14,6,true,(113441/250000)⟩, ⟨14,7,false,(7713/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4973/40000),(351157/1000000)), ((62991/500000),(125043/500000)), ((11559/15625),(436973/500000)), ((134351/200000),(8621/10000)), ((328507/500000),(436973/500000)), ((134351/200000),(8621/10000)), ((113441/250000),(546643/1000000)), ((54227/250000),(7713/25000)), ((22291/125000),(84379/200000)), ((484497/1000000),(7691/10000)), ((879571/1000000),1), ((4973/40000),(172639/500000)), ((12631/62500),(263727/500000)), ((842201/1000000),1)]
def cutGroup3 : List Cut := [⟨15,9,true,(19099/40000)⟩, ⟨16,9,true,(484497/1000000)⟩, ⟨17,5,true,(134351/200000)⟩, ⟨18,4,false,(27313/31250)⟩, ⟨19,0,true,(4973/40000)⟩, ⟨20,11,true,(4973/40000)⟩, ⟨21,2,false,(436973/500000)⟩, ⟨22,4,false,(436973/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31091/250000),(351157/1000000)), ((1971/15625),(125043/500000)), ((11559/15625),(436973/500000)), ((134351/200000),(861577/1000000)), ((134351/200000),(436973/500000)), ((134351/200000),(861577/1000000)), ((113441/250000),(546643/1000000)), ((54227/250000),(7713/25000)), ((22291/125000),(84379/200000)), ((484497/1000000),(7691/10000)), ((879571/1000000),1), ((31091/250000),(172639/500000)), ((12631/62500),(524723/1000000)), ((168681/200000),1)]
def cutGroup4 : List Cut := [⟨23,3,false,(861577/1000000)⟩, ⟨24,5,false,(861577/1000000)⟩, ⟨25,1,true,(1971/15625)⟩, ⟨26,4,true,(134351/200000)⟩, ⟨0,0,true,(31091/250000)⟩, ⟨2,13,true,(168681/200000)⟩, ⟨5,12,false,(524723/1000000)⟩, ⟨6,11,true,(31091/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31091/250000),(351157/1000000)), ((1971/15625),(125043/500000)), ((750699/1000000),(17477/20000)), ((134351/200000),(861577/1000000)), ((134351/200000),(436973/500000)), ((168147/250000),(861577/1000000)), ((113441/250000),(545911/1000000)), ((54227/250000),(307761/1000000)), ((22291/125000),(84379/200000)), ((484497/1000000),(7691/10000)), ((885279/1000000),1), ((31091/250000),(172639/500000)), ((109451/500000),(524723/1000000)), ((427037/500000),1)]
def cutGroup5 : List Cut := [⟨7,2,false,(17477/20000)⟩, ⟨7,10,true,(885279/1000000)⟩, ⟨8,13,true,(427037/500000)⟩, ⟨27,12,true,(109451/500000)⟩, ⟨9,2,true,(750699/1000000)⟩, ⟨9,5,true,(168147/250000)⟩, ⟨9,6,false,(545911/1000000)⟩, ⟨9,7,false,(307761/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31091/250000),(328737/1000000)), ((1971/15625),(49667/200000)), ((750699/1000000),(17477/20000)), ((168513/250000),(861577/1000000)), ((134351/200000),(436973/500000)), ((168147/250000),(861577/1000000)), ((113441/250000),(545911/1000000)), ((54341/250000),(307761/1000000)), ((94669/500000),(419911/1000000)), ((484497/1000000),(768577/1000000)), ((885279/1000000),1), ((31091/250000),(16179/50000)), ((109451/500000),(524723/1000000)), ((427037/500000),1)]
def cutGroup6 : List Cut := [⟨10,8,false,(419911/1000000)⟩, ⟨11,9,false,(768577/1000000)⟩, ⟨12,0,false,(328737/1000000)⟩, ⟨12,7,true,(54341/250000)⟩, ⟨12,11,false,(16179/50000)⟩, ⟨13,8,true,(94669/500000)⟩, ⟨14,1,false,(49667/200000)⟩, ⟨14,3,true,(168513/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6219/50000),(328737/1000000)), ((1971/15625),(49667/200000)), ((750699/1000000),(17477/20000)), ((168513/250000),(214501/250000)), ((134351/200000),(17477/20000)), ((168513/250000),(861577/1000000)), ((454547/1000000),(545911/1000000)), ((54341/250000),(76861/250000)), ((94669/500000),(419911/1000000)), ((121239/250000),(768577/1000000)), ((885279/1000000),1), ((6219/50000),(16179/50000)), ((109451/500000),(524723/1000000)), ((427037/500000),1)]
def cutGroup7 : List Cut := [⟨14,6,true,(454547/1000000)⟩, ⟨14,7,false,(76861/250000)⟩, ⟨16,9,true,(121239/250000)⟩, ⟨17,5,true,(168513/250000)⟩, ⟨18,4,false,(17477/20000)⟩, ⟨19,0,true,(6219/50000)⟩, ⟨20,11,true,(6219/50000)⟩, ⟨23,3,false,(214501/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31121/250000),(328737/1000000)), ((25357/200000),(49667/200000)), ((750699/1000000),(436607/500000)), ((168513/250000),(214501/250000)), ((168513/250000),(17477/20000)), ((168513/250000),(214501/250000)), ((454547/1000000),(545911/1000000)), ((54341/250000),(76861/250000)), ((94669/500000),(419911/1000000)), ((121239/250000),(768577/1000000)), ((885279/1000000),1), ((124487/1000000),(16179/50000)), ((109451/500000),(524579/1000000)), ((427037/500000),1)]
def cutGroup8 : List Cut := [⟨24,5,false,(214501/250000)⟩, ⟨25,1,true,(126767/1000000)⟩, ⟨26,4,true,(168513/250000)⟩, ⟨0,0,true,(31121/250000)⟩, ⟨1,1,true,(25357/200000)⟩, ⟨5,12,false,(524579/1000000)⟩, ⟨6,11,true,(124487/1000000)⟩, ⟨7,2,false,(436607/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31121/250000),(328737/1000000)), ((25357/200000),(49667/200000)), ((376969/500000),(436607/500000)), ((168513/250000),(214501/250000)), ((168513/250000),(17477/20000)), ((675489/1000000),(214501/250000)), ((454547/1000000),(271803/500000)), ((54341/250000),(38109/125000)), ((94669/500000),(13071/31250)), ((121239/250000),(768577/1000000)), ((44763/50000),1), ((124487/1000000),(16179/50000)), ((55323/250000),(524579/1000000)), ((53883/62500),1)]
def cutGroup9 : List Cut := [⟨7,10,true,(44763/50000)⟩, ⟨8,13,true,(53883/62500)⟩, ⟨27,12,true,(55323/250000)⟩, ⟨9,2,true,(376969/500000)⟩, ⟨9,5,true,(675489/1000000)⟩, ⟨9,6,false,(271803/500000)⟩, ⟨9,7,false,(38109/125000)⟩, ⟨10,8,false,(13071/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31121/250000),(319257/1000000)), ((25357/200000),(48689/200000)), ((376969/500000),(436607/500000)), ((135747/200000),(214501/250000)), ((168513/250000),(17477/20000)), ((675489/1000000),(214501/250000)), ((114129/250000),(271803/500000)), ((43497/200000),(38109/125000)), ((190479/1000000),(13071/31250)), ((121239/250000),(191251/250000)), ((44763/50000),1), ((124487/1000000),(316737/1000000)), ((55323/250000),(524579/1000000)), ((53883/62500),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(191251/250000)⟩, ⟨12,0,false,(319257/1000000)⟩, ⟨12,7,true,(43497/200000)⟩, ⟨12,11,false,(316737/1000000)⟩, ⟨13,8,true,(190479/1000000)⟩, ⟨14,1,false,(48689/200000)⟩, ⟨14,3,true,(135747/200000)⟩, ⟨14,6,true,(114129/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124593/1000000),(319257/1000000)), ((25357/200000),(48689/200000)), ((376969/500000),(218299/250000)), ((135747/200000),(214501/250000)), ((168513/250000),(218299/250000)), ((135747/200000),(214501/250000)), ((114129/250000),(271803/500000)), ((43497/200000),(151529/500000)), ((190479/1000000),(13071/31250)), ((121269/250000),(191251/250000)), ((44763/50000),1), ((124593/1000000),(316737/1000000)), ((55323/250000),(524579/1000000)), ((53883/62500),1)]
def cutGroup11 : List Cut := [⟨14,7,false,(151529/500000)⟩, ⟨16,9,true,(121269/250000)⟩, ⟨17,5,true,(135747/200000)⟩, ⟨18,4,false,(436607/500000)⟩, ⟨19,0,true,(124593/1000000)⟩, ⟨20,11,true,(124593/1000000)⟩, ⟨21,2,false,(218299/250000)⟩, ⟨22,4,false,(218299/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨23,3,false,(857341/1000000)⟩, ⟨24,5,false,(857341/1000000)⟩, ⟨25,1,true,(126919/1000000)⟩, ⟨26,4,true,(135747/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmppmmpm
