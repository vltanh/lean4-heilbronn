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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppm

/-! The scalar contradiction of the BC/FS route BoundsRmmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62821505671/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4482952096939/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((98287480959/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-861597/31500500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((775814954921/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6765771750647/345125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((198897501101/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1426113926231/690250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5805562498763/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5805562498763/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (5194437501237/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5194437501237/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppm.Stage1.terminalBox 0 2 5 false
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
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
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (-1,[128, 57]), (1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    signed_clause hs C19.terms (by
      have h := p.upper_area.1
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 38, 51, 40, 4], ⟨24, true, (46971/250000)⟩⟩, ⟨.polynomial 1, [51, 32, 48, 34, 18], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 2, [52, 31, 50, 32, 17], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 3, [52, 1, 50, 33, 19], ⟨138, true, (4017/20000)⟩⟩, ⟨.polynomial 4, [54, 31, 50, 37, 6], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [55, 28, 50, 35, 17], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 6, [46, 29, 43, 30, 6], ⟨127, true, (67021/500000)⟩⟩, ⟨.polynomial 7, [56, 46, 36, 6, 55, 47, 16], ⟨16, true, (13233/100000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (13233/100000)⟩, ⟨127, true, (67021/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨138, true, (4017/20000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨24, true, (46971/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 60, 3, 50, 58, 47, 25], ⟨256, true, (6057/62500)⟩⟩, ⟨.polynomial 9, [39, 61, 55, 51, 58, 0, 25], ⟨126, true, (29163/250000)⟩⟩, ⟨.polynomial 10, [43, 0, 37, 52, 40, 49, 13], ⟨256, true, (639/6250)⟩⟩, ⟨.polynomial 11, [65, 40, 0, 60, 63, 41, 18], ⟨56, true, (142329/1000000)⟩⟩, ⟨.polynomial 12, [51, 8, 46, 44, 50, 41, 19], ⟨468, true, (129253/1000000)⟩⟩, ⟨.polynomial 13, [2, 9, 47, 43, 49, 42, 20], ⟨568, true, (18133/125000)⟩⟩, ⟨.polynomial 14, [39, 7, 50, 38, 52, 37, 20], ⟨178, true, (3731/40000)⟩⟩, ⟨.polynomial 15, [63, 7, 44], ⟨13, true, (31833/100000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (31833/100000)⟩, ⟨178, true, (3731/40000)⟩, ⟨568, true, (18133/125000)⟩, ⟨468, true, (129253/1000000)⟩, ⟨56, true, (142329/1000000)⟩, ⟨256, true, (639/6250)⟩, ⟨126, true, (29163/250000)⟩, ⟨256, true, (6057/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 50, 3], ⟨248, true, (315253/1000000)⟩⟩, ⟨.polynomial 17, [6, 51, 3], ⟨258, true, (21269/62500)⟩⟩, ⟨.polynomial 18, [41, 39, 3], ⟨158, true, (11171/40000)⟩⟩, ⟨.polynomial 19, [46], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [36, 17, 8, 68, 31, 21], ⟨569, false, (131451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [35, 49, 64, 69, 66, 15, 42], ⟨567, true, (51151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [30, 19, 11, 64, 75, 6, 68], ⟨16, true, (146567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [31, 20, 12, 65, 6, 54, 48], ⟨468, true, (137059/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (137059/1000000)⟩, ⟨16, true, (146567/1000000)⟩, ⟨567, true, (51151/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, true, (11171/40000)⟩, ⟨258, true, (21269/62500)⟩, ⟨248, true, (315253/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [31, 53, 14, 66, 6, 22, 5], ⟨568, true, (32013/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 44, 45, 3, 71, 2, 69], ⟨17, true, (63449/500000)⟩⟩, ⟨.polynomial 20, [74, 3, 55], ⟨13, true, (332567/1000000)⟩⟩, ⟨.polynomial 21, [72, 1, 50], ⟨15, true, (156449/500000)⟩⟩, ⟨.polynomial 22, [67, 62, 4], ⟨248, true, (323059/1000000)⟩⟩, ⟨.polynomial 23, [18, 63, 4], ⟨258, true, (71061/200000)⟩⟩, ⟨.polynomial 3, [3, 28, 77, 60, 46], ⟨138, true, (103521/500000)⟩⟩, ⟨.polynomial 24, [64, 0, 62, 61, 11], ⟨358, true, (51893/500000)⟩⟩]
def state3 : List Endpoint := [⟨358, true, (51893/500000)⟩, ⟨138, true, (103521/500000)⟩, ⟨258, true, (71061/200000)⟩, ⟨248, true, (323059/1000000)⟩, ⟨15, true, (156449/500000)⟩, ⟨13, true, (332567/1000000)⟩, ⟨17, true, (63449/500000)⟩, ⟨568, true, (32013/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 25, [72, 57, 3, 59, 38], ⟨148, true, (7771/40000)⟩⟩, ⟨.polynomial 9, [63, 85, 5, 75, 6, 22, 49], ⟨126, true, (128193/1000000)⟩⟩, ⟨.polynomial 10, [67, 0, 61, 76, 64, 73, 14], ⟨256, true, (126267/1000000)⟩⟩, ⟨.polynomial 13, [0, 4, 69, 65, 5, 64, 42], ⟨568, true, (164313/1000000)⟩⟩, ⟨.polynomial 14, [61, 29, 6, 60, 7, 59, 42], ⟨178, true, (54749/500000)⟩⟩, ⟨.polynomial 26, [67, 80, 9, 65, 10, 1, 53], ⟨168, true, (30349/200000)⟩⟩, ⟨.polynomial 17, [3, 72, 2], ⟨258, true, (19179/50000)⟩⟩, ⟨.polynomial 27, [5, 73, 1], ⟨128, true, (186469/500000)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (186469/500000)⟩, ⟨258, true, (19179/50000)⟩, ⟨168, true, (30349/200000)⟩, ⟨178, true, (54749/500000)⟩, ⟨568, true, (164313/1000000)⟩, ⟨256, true, (126267/1000000)⟩, ⟨126, true, (128193/1000000)⟩, ⟨148, true, (7771/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨128, true, (186469/500000)⟩, ⟨258, true, (19179/50000)⟩, ⟨178, true, (54749/500000)⟩, ⟨256, true, (126267/1000000)⟩, ⟨126, true, (128193/1000000)⟩, ⟨148, true, (7771/40000)⟩, ⟨358, true, (51893/500000)⟩, ⟨248, true, (323059/1000000)⟩, ⟨15, true, (156449/500000)⟩, ⟨13, true, (332567/1000000)⟩, ⟨567, true, (51151/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨127, true, (67021/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 5, 6, 7, 8, 11, 12, 13, 18, 19, 20, 33, 34, 37, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 95] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 18, [32, 30, 2], ⟨158, true, (147749/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [22, 16, 4, 50, 59, 10, 9], ⟨16, true, (160331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [22, 40, 6, 51, 9, 42, 7], ⟨468, true, (17461/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [23, 41, 7, 52, 4, 9, 2], ⟨568, true, (85113/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [15, 32, 33, 14, 12, 2, 55], ⟨17, true, (66821/500000)⟩⟩, ⟨.polynomial 20, [59, 3, 43], ⟨13, true, (346331/1000000)⟩⟩, ⟨.polynomial 21, [58, 1, 38], ⟨15, true, (159821/500000)⟩⟩, ⟨.polynomial 22, [53, 50, 4], ⟨248, true, (40711/125000)⟩⟩]
def state5 : List Endpoint := [⟨248, true, (40711/125000)⟩, ⟨15, true, (159821/500000)⟩, ⟨13, true, (346331/1000000)⟩, ⟨17, true, (66821/500000)⟩, ⟨568, true, (85113/500000)⟩, ⟨468, true, (17461/125000)⟩, ⟨16, true, (160331/1000000)⟩, ⟨158, true, (147749/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 23, [11, 51, 4], ⟨258, true, (389493/1000000)⟩⟩, ⟨.polynomial 0, [67, 1, 65, 56, 26], ⟨24, true, (193057/1000000)⟩⟩, ⟨.polynomial 3, [4, 16, 63, 49, 36], ⟨138, true, (20961/100000)⟩⟩, ⟨.polynomial 24, [53, 0, 51, 50, 23], ⟨358, true, (52113/500000)⟩⟩, ⟨.polynomial 25, [59, 46, 4, 48, 31], ⟨148, true, (97669/500000)⟩⟩, ⟨.polynomial 9, [52, 70, 6, 62, 7, 16, 39], ⟨126, true, (17501/125000)⟩⟩, ⟨.polynomial 10, [56, 0, 50, 63, 53, 60, 26], ⟨256, true, (128291/1000000)⟩⟩, ⟨.polynomial 13, [0, 4, 58, 54, 6, 53, 35], ⟨568, true, (34053/200000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (34053/200000)⟩, ⟨256, true, (128291/1000000)⟩, ⟨126, true, (17501/125000)⟩, ⟨148, true, (97669/500000)⟩, ⟨358, true, (52113/500000)⟩, ⟨138, true, (20961/100000)⟩, ⟨24, true, (193057/1000000)⟩, ⟨258, true, (389493/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 28, [6, 48, 63, 68, 74, 51, 40], ⟨257, true, (93653/1000000)⟩⟩, ⟨.polynomial 29, [4, 0, 17, 52, 9, 49, 35], ⟨578, true, (94999/1000000)⟩⟩, ⟨.polynomial 14, [52, 31, 9, 51, 10, 50, 37], ⟨178, true, (5723/50000)⟩⟩, ⟨.polynomial 26, [58, 69, 12, 56, 13, 3, 45], ⟨168, true, (157393/1000000)⟩⟩, ⟨.polynomial 17, [5, 63, 4], ⟨258, true, (97889/250000)⟩⟩, ⟨.polynomial 27, [7, 64, 1], ⟨128, true, (390401/1000000)⟩⟩, ⟨.polynomial 18, [54, 4, 3], ⟨158, true, (302459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 60, 73, 77, 16, 62, 0], ⟨156, true, (342859/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (342859/1000000)⟩, ⟨158, true, (302459/1000000)⟩, ⟨128, true, (390401/1000000)⟩, ⟨258, true, (97889/250000)⟩, ⟨168, true, (157393/1000000)⟩, ⟨178, true, (5723/50000)⟩, ⟨578, true, (94999/1000000)⟩, ⟨257, true, (93653/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 61, 74, 78, 76, 38, 6], ⟨567, true, (12829/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [46, 40, 10, 74, 83, 19, 18], ⟨16, true, (164153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 64, 12, 75, 18, 66, 13], ⟨468, true, (8763/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [47, 65, 13, 76, 6, 15, 4], ⟨568, true, (172647/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 56, 57, 3, 21, 2, 79], ⟨17, true, (135137/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [40, 57, 58, 4, 74, 15, 73], ⟨127, true, (16801/125000)⟩⟩, ⟨.polynomial 20, [84, 4, 68], ⟨13, true, (350153/1000000)⟩⟩, ⟨.polynomial 21, [83, 2, 63], ⟨15, true, (321137/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (321137/1000000)⟩, ⟨13, true, (350153/1000000)⟩, ⟨127, true, (16801/125000)⟩, ⟨17, true, (135137/1000000)⟩, ⟨568, true, (172647/1000000)⟩, ⟨468, true, (8763/62500)⟩, ⟨16, true, (164153/1000000)⟩, ⟨567, true, (12829/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨15, true, (321137/1000000)⟩, ⟨13, true, (350153/1000000)⟩, ⟨127, true, (16801/125000)⟩, ⟨568, true, (172647/1000000)⟩, ⟨468, true, (8763/62500)⟩, ⟨16, true, (164153/1000000)⟩, ⟨156, true, (342859/1000000)⟩, ⟨128, true, (390401/1000000)⟩, ⟨578, true, (94999/1000000)⟩, ⟨256, true, (128291/1000000)⟩, ⟨358, true, (52113/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 8, 10, 14, 17, 20, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [43, 40, 4], ⟨248, true, (5097/15625)⟩⟩, ⟨.polynomial 23, [10, 41, 4], ⟨258, true, (196969/500000)⟩⟩, ⟨.polynomial 3, [3, 12, 52, 38, 26], ⟨138, true, (210239/1000000)⟩⟩, ⟨.polynomial 24, [42, 0, 40, 39, 15], ⟨358, true, (52167/500000)⟩⟩, ⟨.polynomial 25, [48, 35, 3, 37, 22], ⟨148, true, (48887/250000)⟩⟩, ⟨.polynomial 30, [6, 38, 5, 43, 20], ⟨14, true, (271723/1000000)⟩⟩, ⟨.polynomial 9, [42, 60, 6, 52, 7, 15, 30], ⟨126, true, (5661/40000)⟩⟩, ⟨.polynomial 10, [46, 0, 40, 53, 43, 50, 19], ⟨256, true, (128551/1000000)⟩⟩]
def state9 : List Endpoint := [⟨256, true, (128551/1000000)⟩, ⟨126, true, (5661/40000)⟩, ⟨14, true, (271723/1000000)⟩, ⟨148, true, (48887/250000)⟩, ⟨358, true, (52167/500000)⟩, ⟨138, true, (210239/1000000)⟩, ⟨258, true, (196969/500000)⟩, ⟨248, true, (5097/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [60, 3, 4, 2, 58, 41, 20], ⟨58, true, (290939/1000000)⟩⟩, ⟨.polynomial 32, [64, 17, 16, 58, 62, 38, 30], ⟨257, true, (94409/1000000)⟩⟩, ⟨.polynomial 29, [5, 0, 17, 42, 9, 39, 27], ⟨578, true, (48549/500000)⟩⟩, ⟨.polynomial 33, [7, 16, 2, 46, 61, 17, 35], ⟨168, true, (79773/500000)⟩⟩, ⟨.polynomial 14, [43, 14, 10, 42, 11, 41, 30], ⟨178, true, (115179/1000000)⟩⟩, ⟨.polynomial 17, [5, 53, 16], ⟨258, true, (197099/500000)⟩⟩, ⟨.polynomial 27, [7, 54, 2], ⟨128, true, (394071/1000000)⟩⟩, ⟨.polynomial 18, [44, 4, 2], ⟨158, true, (305277/1000000)⟩⟩]
def state10 : List Endpoint := [⟨158, true, (305277/1000000)⟩, ⟨128, true, (394071/1000000)⟩, ⟨258, true, (197099/500000)⟩, ⟨178, true, (115179/1000000)⟩, ⟨168, true, (79773/500000)⟩, ⟨578, true, (48549/500000)⟩, ⟨257, true, (94409/1000000)⟩, ⟨58, true, (290939/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [39, 50, 63, 67, 16, 52, 0], ⟨156, true, (344993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [40, 51, 64, 68, 66, 30, 6], ⟨567, true, (102979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 32, 10, 64, 73, 19, 18], ⟨16, true, (82539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [38, 54, 12, 65, 18, 56, 14], ⟨468, true, (140311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [39, 55, 13, 66, 6, 16, 4], ⟨568, true, (86747/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 47, 48, 3, 21, 2, 69], ⟨17, true, (135479/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [33, 48, 49, 4, 64, 15, 63], ⟨127, true, (134623/1000000)⟩⟩, ⟨.polynomial 20, [74, 4, 58], ⟨13, true, (175539/500000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (175539/500000)⟩, ⟨127, true, (134623/1000000)⟩, ⟨17, true, (135479/1000000)⟩, ⟨568, true, (86747/500000)⟩, ⟨468, true, (140311/1000000)⟩, ⟨16, true, (82539/500000)⟩, ⟨567, true, (102979/1000000)⟩, ⟨156, true, (344993/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [73, 2, 53], ⟨15, true, (321479/1000000)⟩⟩, ⟨.polynomial 22, [68, 65, 5], ⟨248, true, (326311/1000000)⟩⟩, ⟨.polynomial 23, [18, 66, 5], ⟨258, true, (79009/200000)⟩⟩, ⟨.polynomial 3, [3, 23, 77, 63, 51], ⟨138, true, (26299/125000)⟩⟩, ⟨.polynomial 24, [67, 0, 65, 64, 40], ⟨358, true, (2609/25000)⟩⟩, ⟨.polynomial 25, [73, 60, 3, 62, 47], ⟨148, true, (19559/100000)⟩⟩, ⟨.polynomial 30, [6, 63, 5, 68, 45], ⟨14, true, (68047/250000)⟩⟩, ⟨.polynomial 9, [67, 85, 6, 77, 7, 23, 55], ⟨126, true, (141801/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (141801/1000000)⟩, ⟨14, true, (68047/250000)⟩, ⟨148, true, (19559/100000)⟩, ⟨358, true, (2609/25000)⟩, ⟨138, true, (26299/125000)⟩, ⟨258, true, (79009/200000)⟩, ⟨248, true, (326311/1000000)⟩, ⟨15, true, (321479/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [71, 0, 65, 78, 68, 75, 44], ⟨256, true, (64299/500000)⟩⟩, ⟨.polynomial 31, [85, 3, 4, 2, 83, 66, 45], ⟨58, true, (291047/1000000)⟩⟩, ⟨.polynomial 32, [89, 23, 19, 83, 87, 63, 55], ⟨257, true, (95121/1000000)⟩⟩, ⟨.polynomial 29, [5, 0, 20, 67, 9, 64, 52], ⟨578, true, (48831/500000)⟩⟩, ⟨.polynomial 33, [7, 17, 2, 71, 86, 19, 60], ⟨168, true, (5011/31250)⟩⟩, ⟨.polynomial 14, [68, 14, 10, 67, 11, 66, 55], ⟨178, true, (115371/1000000)⟩⟩, ⟨.polynomial 17, [5, 78, 17], ⟨258, true, (98773/250000)⟩⟩, ⟨.polynomial 27, [7, 79, 2], ⟨128, true, (395153/1000000)⟩⟩]
def state13 : List Endpoint := [⟨128, true, (395153/1000000)⟩, ⟨258, true, (98773/250000)⟩, ⟨178, true, (115371/1000000)⟩, ⟨168, true, (5011/31250)⟩, ⟨578, true, (48831/500000)⟩, ⟨257, true, (95121/1000000)⟩, ⟨58, true, (291047/1000000)⟩, ⟨256, true, (64299/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨128, true, (395153/1000000)⟩, ⟨258, true, (98773/250000)⟩, ⟨178, true, (115371/1000000)⟩, ⟨578, true, (48831/500000)⟩, ⟨256, true, (64299/500000)⟩, ⟨126, true, (141801/1000000)⟩, ⟨148, true, (19559/100000)⟩, ⟨358, true, (2609/25000)⟩, ⟨248, true, (326311/1000000)⟩, ⟨15, true, (321479/1000000)⟩, ⟨13, true, (175539/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 7, 8, 10, 11, 14, 15, 16, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [29, 3, 2], ⟨158, true, (306033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [24, 35, 48, 52, 10, 37, 0], ⟨156, true, (69111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [25, 36, 49, 53, 51, 15, 5], ⟨567, true, (103073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [23, 17, 7, 49, 58, 13, 12], ⟨16, true, (82647/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [23, 39, 9, 50, 12, 41, 10], ⟨468, true, (35083/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [24, 40, 10, 51, 6, 12, 4], ⟨568, true, (34749/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [17, 32, 33, 3, 15, 2, 54], ⟨17, true, (67779/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [18, 33, 34, 4, 49, 12, 48], ⟨127, true, (67331/500000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (67331/500000)⟩, ⟨17, true, (67779/500000)⟩, ⟨568, true, (34749/200000)⟩, ⟨468, true, (35083/250000)⟩, ⟨16, true, (82647/500000)⟩, ⟨567, true, (103073/1000000)⟩, ⟨156, true, (69111/200000)⟩, ⟨158, true, (306033/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [59, 4, 43], ⟨13, true, (175647/500000)⟩⟩, ⟨.polynomial 21, [58, 2, 38], ⟨15, true, (160779/500000)⟩⟩, ⟨.polynomial 22, [53, 50, 5], ⟨248, true, (81583/250000)⟩⟩, ⟨.polynomial 23, [15, 51, 5], ⟨258, true, (395343/1000000)⟩⟩, ⟨.polynomial 3, [3, 19, 62, 48, 36], ⟨138, true, (52607/250000)⟩⟩, ⟨.polynomial 24, [52, 0, 50, 49, 25], ⟨358, true, (52183/500000)⟩⟩, ⟨.polynomial 25, [58, 45, 3, 47, 32], ⟨148, true, (97799/500000)⟩⟩, ⟨.polynomial 30, [6, 48, 5, 53, 30], ⟨14, true, (34037/125000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (34037/125000)⟩, ⟨148, true, (97799/500000)⟩, ⟨358, true, (52183/500000)⟩, ⟨138, true, (52607/250000)⟩, ⟨258, true, (395343/1000000)⟩, ⟨248, true, (81583/250000)⟩, ⟨15, true, (160779/500000)⟩, ⟨13, true, (175647/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [52, 70, 6, 62, 7, 20, 40], ⟨126, true, (7093/50000)⟩⟩, ⟨.polynomial 10, [56, 0, 50, 63, 53, 60, 29], ⟨256, true, (4019/31250)⟩⟩, ⟨.polynomial 31, [70, 3, 4, 2, 68, 51, 30], ⟨58, true, (29107/100000)⟩⟩, ⟨.polynomial 32, [74, 22, 19, 68, 72, 48, 40], ⟨257, true, (3813/40000)⟩⟩, ⟨.polynomial 29, [5, 0, 20, 52, 9, 49, 37], ⟨578, true, (3913/40000)⟩⟩, ⟨.polynomial 33, [7, 17, 2, 56, 71, 19, 45], ⟨168, true, (2007/12500)⟩⟩, ⟨.polynomial 14, [53, 14, 10, 52, 11, 51, 40], ⟨178, true, (115419/1000000)⟩⟩, ⟨.polynomial 27, [6, 63, 1], ⟨128, true, (19771/50000)⟩⟩]
def state16 : List Endpoint := [⟨128, true, (19771/50000)⟩, ⟨178, true, (115419/1000000)⟩, ⟨168, true, (2007/12500)⟩, ⟨578, true, (3913/40000)⟩, ⟨257, true, (3813/40000)⟩, ⟨58, true, (29107/100000)⟩, ⟨256, true, (4019/31250)⟩, ⟨126, true, (7093/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [53, 3, 1], ⟨158, true, (76561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 59, 72, 76, 15, 61, 0], ⟨156, true, (34571/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 60, 73, 77, 75, 39, 5], ⟨567, true, (1031/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 41, 9, 73, 82, 18, 17], ⟨16, true, (5167/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [47, 63, 11, 74, 17, 65, 13], ⟨468, true, (8771/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [40, 55, 56, 2, 19, 1, 77], ⟨17, true, (16947/125000)⟩⟩, ⟨.polynomial 20, [81, 2, 65], ⟨13, true, (21959/62500)⟩⟩, ⟨.polynomial 21, [80, 1, 60], ⟨15, true, (40197/125000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (40197/125000)⟩, ⟨13, true, (21959/62500)⟩, ⟨17, true, (16947/125000)⟩, ⟨468, true, (8771/62500)⟩, ⟨16, true, (5167/31250)⟩, ⟨567, true, (1031/10000)⟩, ⟨156, true, (34571/100000)⟩, ⟨158, true, (76561/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (40197/125000)⟩, ⟨13, true, (21959/62500)⟩, ⟨17, true, (16947/125000)⟩, ⟨468, true, (8771/62500)⟩, ⟨16, true, (5167/31250)⟩, ⟨156, true, (34571/100000)⟩, ⟨128, true, (19771/50000)⟩, ⟨578, true, (3913/40000)⟩, ⟨256, true, (4019/31250)⟩, ⟨358, true, (52183/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 8, 11, 14, 18, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [40, 39, 3], ⟨248, true, (5099/15625)⟩⟩, ⟨.polynomial 3, [2, 10, 48, 36, 24], ⟨138, true, (52609/250000)⟩⟩, ⟨.polynomial 24, [40, 0, 38, 37, 13], ⟨358, true, (6523/62500)⟩⟩, ⟨.polynomial 25, [44, 33, 2, 35, 20], ⟨148, true, (489/2500)⟩⟩, ⟨.polynomial 30, [5, 36, 4, 41, 18], ⟨14, true, (272321/1000000)⟩⟩, ⟨.polynomial 9, [40, 56, 5, 48, 6, 13, 28], ⟨126, true, (141873/1000000)⟩⟩, ⟨.polynomial 10, [44, 0, 38, 49, 41, 46, 17], ⟨256, true, (128611/1000000)⟩⟩, ⟨.polynomial 31, [56, 3, 4, 2, 54, 39, 18], ⟨58, true, (72769/250000)⟩⟩]
def state18 : List Endpoint := [⟨58, true, (72769/250000)⟩, ⟨256, true, (128611/1000000)⟩, ⟨126, true, (141873/1000000)⟩, ⟨14, true, (272321/1000000)⟩, ⟨148, true, (489/2500)⟩, ⟨358, true, (6523/62500)⟩, ⟨138, true, (52609/250000)⟩, ⟨248, true, (5099/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [60, 15, 14, 54, 58, 36, 28], ⟨257, true, (47689/500000)⟩⟩, ⟨.polynomial 29, [5, 0, 15, 40, 8, 37, 25], ⟨578, true, (48933/500000)⟩⟩, ⟨.polynomial 33, [7, 14, 2, 44, 57, 15, 33], ⟨168, true, (20077/125000)⟩⟩, ⟨.polynomial 34, [54, 4, 24], ⟨235, true, (92721/250000)⟩⟩, ⟨.polynomial 27, [6, 51, 1], ⟨128, true, (395489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [35, 46, 57, 61, 59, 25, 3], ⟨567, true, (51553/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [35, 42, 16, 60, 65, 7, 8], ⟨267, true, (53601/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [34, 28, 8, 58, 67, 16, 15], ⟨16, true, (41339/250000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (41339/250000)⟩, ⟨267, true, (53601/500000)⟩, ⟨567, true, (51553/500000)⟩, ⟨128, true, (395489/1000000)⟩, ⟨235, true, (92721/250000)⟩, ⟨168, true, (20077/125000)⟩, ⟨578, true, (48933/500000)⟩, ⟨257, true, (47689/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [34, 50, 10, 59, 15, 52, 12], ⟨468, true, (140337/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [27, 42, 43, 3, 17, 1, 62], ⟨17, true, (135581/1000000)⟩⟩, ⟨.polynomial 20, [66, 2, 52], ⟨13, true, (87839/250000)⟩⟩, ⟨.polynomial 21, [65, 1, 47], ⟨15, true, (321581/1000000)⟩⟩, ⟨.polynomial 22, [60, 59, 3], ⟨248, true, (326337/1000000)⟩⟩, ⟨.polynomial 30, [2, 53, 1, 58, 35], ⟨14, true, (272327/1000000)⟩⟩, ⟨.polynomial 9, [57, 73, 2, 65, 3, 15, 45], ⟨126, true, (141877/1000000)⟩⟩, ⟨.polynomial 32, [75, 13, 10, 69, 73, 51, 43], ⟨257, true, (95391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (95391/1000000)⟩, ⟨126, true, (141877/1000000)⟩, ⟨14, true, (272327/1000000)⟩, ⟨248, true, (326337/1000000)⟩, ⟨15, true, (321581/1000000)⟩, ⟨13, true, (87839/250000)⟩, ⟨17, true, (135581/1000000)⟩, ⟨468, true, (140337/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨257, true, (95391/1000000)⟩, ⟨126, true, (141877/1000000)⟩, ⟨14, true, (272327/1000000)⟩, ⟨248, true, (326337/1000000)⟩, ⟨15, true, (321581/1000000)⟩, ⟨13, true, (87839/250000)⟩, ⟨267, true, (53601/500000)⟩, ⟨128, true, (395489/1000000)⟩, ⟨235, true, (92721/250000)⟩, ⟨256, true, (128611/1000000)⟩, ⟨148, true, (489/2500)⟩, ⟨569, false, (131451/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨28, false, (5805562498763/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (5194437501237/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 9, 11, 12, 17, 20, 34, 35, 36, 37, 39, 40, 43, 46, 48, 49, 50, 51, 52, 53, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [10, 0, 7, 25, 3, 23, 16], ⟨578, true, (24469/250000)⟩⟩, ⟨.polynomial 35, [35, 2, 28], ⟨123, true, (327877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [21, 32, 37, 42, 4, 34, 12], ⟨146, true, (257863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [21, 29, 38, 42, 40, 16, 2], ⟨567, true, (25777/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [21, 18, 13, 38, 45, 9, 8], ⟨16, true, (82679/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [16, 25, 26, 1, 9, 0, 41], ⟨17, true, (67791/500000)⟩⟩, ⟨.polynomial 36, [2, 27, 26], ⟨569, true, (72277/250000)⟩⟩, ⟨.polynomial 37, [36, 37, 4, 40, 34, 10, 22], ⟨346, true, (56599/500000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (56599/500000)⟩, ⟨569, true, (72277/250000)⟩, ⟨17, true, (67791/500000)⟩, ⟨16, true, (82679/500000)⟩, ⟨567, true, (25777/250000)⟩, ⟨146, true, (257863/1000000)⟩, ⟨123, true, (327877/1000000)⟩, ⟨578, true, (24469/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [42, 39, 0], ⟨234, true, (149599/500000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (149599/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-149599/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-92721/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-327877/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-326337/1000000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-72277/250000),[])]
def factor5 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-67791/500000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-53601/500000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor12 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (149599/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((149599/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (92721/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((92721/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (327877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((327877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (326337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((326337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (72277/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((72277/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (67791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((67791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (53601/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((53601/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((124077/1000000),(467911/1000000)), ((30927/250000),(229093/500000)), ((142251/250000),(872709/1000000)), ((265977/500000),(216329/250000)), ((265673/500000),(872709/1000000)), ((266039/500000),(875843/1000000)), ((71359/200000),(643351/1000000)), ((124077/1000000),(39303/100000)), ((45073/250000),(12877/20000)), ((312187/500000),(876003/1000000)), ((741973/1000000),1), ((134709/1000000),(19829/40000)), ((30927/250000),(27181/50000)), ((140839/200000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(502417/1000000)), ((529671/1000000),(220/251)), ((247913/500000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((126891/500000),(161721/250000)), ((31/251),(533911/1000000)), ((90029/500000),(161721/250000)), ((69323/125000),(220/251)), ((702049/1000000),1), ((31/251),(252087/500000)), ((31/251),(546649/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(535137/1000000)⟩, ⟨1,1,false,(505611/1000000)⟩, ⟨2,1,false,(502417/1000000)⟩, ⟨3,3,true,(247913/500000)⟩, ⟨3,11,false,(252087/500000)⟩, ⟨4,12,false,(546649/1000000)⟩, ⟨5,8,true,(90029/500000)⟩, ⟨6,6,true,(126891/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(232729/500000)), ((22613/40000),(437551/500000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(399223/1000000)), ((90029/500000),(161721/250000)), ((600777/1000000),(220/251)), ((702049/1000000),1), ((8243/62500),(252087/500000)), ((31/251),(546649/1000000)), ((702049/1000000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(600777/1000000)⟩, ⟨8,7,false,(399223/1000000)⟩, ⟨9,1,false,(232729/500000)⟩, ⟨9,6,true,(88279/250000)⟩, ⟨10,2,true,(22613/40000)⟩, ⟨11,3,true,(529671/1000000)⟩, ⟨12,11,true,(8243/62500)⟩, ⟨13,2,false,(437551/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(470329/1000000)), ((31/251),(461587/1000000)), ((22613/40000),(437551/500000)), ((529671/1000000),(54257/62500)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(322729/500000)), ((15467/125000),(15967/40000)), ((90029/500000),(161721/250000)), ((622671/1000000),(220/251)), ((184209/250000),1), ((8243/62500),(252087/500000)), ((31/251),(273281/500000)), ((702049/1000000),1)]
def cutGroup2 : List Cut := [⟨13,10,true,(184209/250000)⟩, ⟨14,3,false,(54257/62500)⟩, ⟨15,7,true,(15467/125000)⟩, ⟨4,12,false,(273281/500000)⟩, ⟨16,6,false,(322729/500000)⟩, ⟨7,9,true,(622671/1000000)⟩, ⟨8,7,false,(15967/40000)⟩, ⟨9,1,false,(461587/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15467/125000),(470329/1000000)), ((61811/500000),(461587/1000000)), ((22613/40000),(10921/12500)), ((529671/1000000),(54257/62500)), ((529671/1000000),(10921/12500)), ((529671/1000000),(876029/1000000)), ((71113/200000),(322729/500000)), ((15467/125000),(15967/40000)), ((90029/500000),(161721/250000)), ((622671/1000000),(220/251)), ((184209/250000),1), ((8243/62500),(252087/500000)), ((61811/500000),(273281/500000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨9,6,true,(71113/200000)⟩, ⟨17,4,false,(437551/500000)⟩, ⟨18,0,true,(15467/125000)⟩, ⟨19,2,false,(10921/12500)⟩, ⟨20,4,false,(10921/12500)⟩, ⟨21,5,false,(876029/1000000)⟩, ⟨22,12,true,(61811/500000)⟩, ⟨23,1,true,(61811/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12399/100000),(468541/1000000)), ((123663/1000000),(461587/1000000)), ((283887/500000),(10921/12500)), ((265673/500000),(54257/62500)), ((132473/250000),(10921/12500)), ((265713/500000),(876029/1000000)), ((71113/200000),(322729/500000)), ((15467/125000),(15967/40000)), ((90029/500000),(161721/250000)), ((622671/1000000),(220/251)), ((184209/250000),1), ((134709/1000000),(252087/500000)), ((61811/500000),(273281/500000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨10,2,true,(283887/500000)⟩, ⟨24,5,true,(265713/500000)⟩, ⟨25,0,false,(468541/1000000)⟩, ⟨25,4,true,(132473/250000)⟩, ⟨11,3,true,(265673/500000)⟩, ⟨26,0,true,(12399/100000)⟩, ⟨27,1,true,(123663/1000000)⟩, ⟨12,11,true,(134709/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12399/100000),(468541/1000000)), ((123663/1000000),(461587/1000000)), ((283887/500000),(436597/500000)), ((265673/500000),(216329/250000)), ((132473/250000),(10921/12500)), ((265713/500000),(876003/1000000)), ((71113/200000),(322729/500000)), ((124077/1000000),(15967/40000)), ((90029/500000),(161721/250000)), ((622671/1000000),(220/251)), ((741973/1000000),1), ((134709/1000000),(19829/40000)), ((123663/1000000),(273281/500000)), ((140839/200000),1)]
def cutGroup5 : List Cut := [⟨28,12,true,(123663/1000000)⟩, ⟨3,11,false,(19829/40000)⟩, ⟨13,2,false,(436597/500000)⟩, ⟨13,10,true,(741973/1000000)⟩, ⟨14,3,false,(216329/250000)⟩, ⟨29,5,false,(876003/1000000)⟩, ⟨29,13,true,(140839/200000)⟩, ⟨15,7,true,(124077/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12399/100000),(468541/1000000)), ((123663/1000000),(229093/500000)), ((283887/500000),(436597/500000)), ((265673/500000),(216329/250000)), ((132473/250000),(10921/12500)), ((265713/500000),(876003/1000000)), ((71113/200000),(643351/1000000)), ((124077/1000000),(39303/100000)), ((45073/250000),(12877/20000)), ((312187/500000),(876003/1000000)), ((741973/1000000),1), ((134709/1000000),(19829/40000)), ((123663/1000000),(27181/50000)), ((140839/200000),1)]
def cutGroup6 : List Cut := [⟨4,12,false,(27181/50000)⟩, ⟨16,6,false,(643351/1000000)⟩, ⟨30,9,false,(876003/1000000)⟩, ⟨5,8,true,(45073/250000)⟩, ⟨7,9,true,(312187/500000)⟩, ⟨31,8,false,(12877/20000)⟩, ⟨8,7,false,(39303/100000)⟩, ⟨9,1,false,(229093/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124077/1000000),(468541/1000000)), ((30927/250000),(229093/500000)), ((283887/500000),(872709/1000000)), ((265673/500000),(216329/250000)), ((132473/250000),(872709/1000000)), ((265713/500000),(875843/1000000)), ((71359/200000),(643351/1000000)), ((124077/1000000),(39303/100000)), ((45073/250000),(12877/20000)), ((312187/500000),(876003/1000000)), ((741973/1000000),1), ((134709/1000000),(19829/40000)), ((30927/250000),(27181/50000)), ((140839/200000),1)]
def cutGroup7 : List Cut := [⟨9,6,true,(71359/200000)⟩, ⟨17,4,false,(436597/500000)⟩, ⟨18,0,true,(124077/1000000)⟩, ⟨19,2,false,(872709/1000000)⟩, ⟨20,4,false,(872709/1000000)⟩, ⟨21,5,false,(875843/1000000)⟩, ⟨22,12,true,(30927/250000)⟩, ⟨23,1,true,(30927/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨10,2,true,(142251/250000)⟩, ⟨32,4,true,(265673/500000)⟩, ⟨24,5,true,(266039/500000)⟩, ⟨25,0,false,(467911/1000000)⟩, ⟨11,3,true,(265977/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state22, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  exact coordinate_bounds p hbox hs hstate22


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10836792679/62500000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1215499439/20000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-98183277599/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3032710823/31250000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21343955461/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-42575468969/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-34742056119/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-179052883/1600000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-572418061/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((14246316509/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (117007553979/250000000000)⟩, ⟨359, false, (749001/1000000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨134, false, (217463273723/250000000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨248, false, (160056267311/250000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨234, false, (162030637329/250000000000)⟩, ⟨59, false, (656067202923/1000000000000)⟩, ⟨15, false, (328036477047/500000000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨13, false, (328036477047/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (294095320589/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (85150802941/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (275691703781/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (117007553979/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((117007553979/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (749001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((749001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (217463273723/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((217463273723/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (103602420307/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((103602420307/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (160056267311/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((160056267311/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218635181471/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218635181471/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (164861833837/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164861833837/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (656007282843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((656007282843/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (749001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((749001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (162030637329/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((162030637329/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (656067202923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((656067202923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (328036477047/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((328036477047/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (246092264063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((246092264063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (328036477047/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((328036477047/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (162945984029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((162945984029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (120163746351/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((120163746351/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (294095320589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-294095320589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (268010752153/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-268010752153/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (132992446021/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-132992446021/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85150802941/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85150802941/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (66502648117/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-66502648117/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (325570661647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-325570661647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (275691703781/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-275691703781/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [51, 43, 49, 45, 14], ⟨56, true, (165703/1000000)⟩⟩, ⟨.polynomial 1, [55, 39, 53, 41, 5], ⟨24, true, (52599/250000)⟩⟩, ⟨.polynomial 2, [53, 34, 50, 36, 19], ⟨358, true, (106529/1000000)⟩⟩, ⟨.polynomial 3, [53, 35, 51, 36, 20], ⟨138, true, (214017/1000000)⟩⟩, ⟨.polynomial 4, [55, 34, 53, 35, 19], ⟨356, true, (77071/500000)⟩⟩, ⟨.polynomial 5, [45, 31, 43, 33, 12], ⟨148, true, (193069/1000000)⟩⟩, ⟨.polynomial 6, [57, 30, 52, 37, 18], ⟨357, true, (77071/500000)⟩⟩, ⟨.polynomial 7, [57, 35, 54, 40, 9], ⟨14, true, (129631/500000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (129631/500000)⟩, ⟨357, true, (77071/500000)⟩, ⟨148, true, (193069/1000000)⟩, ⟨356, true, (77071/500000)⟩, ⟨138, true, (214017/1000000)⟩, ⟨358, true, (106529/1000000)⟩, ⟨24, true, (52599/250000)⟩, ⟨56, true, (165703/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 32, 55, 33, 8], ⟨17, true, (21391/200000)⟩⟩, ⟨.polynomial 9, [49, 33, 46, 34, 9], ⟨127, true, (86697/500000)⟩⟩, ⟨.polynomial 10, [60, 49, 40, 8, 59, 50, 20], ⟨16, true, (36641/250000)⟩⟩, ⟨.polynomial 11, [41, 49, 40, 51, 7, 50, 21], ⟨168, true, (36771/250000)⟩⟩, ⟨.polynomial 12, [45, 65, 4, 54, 62, 51, 29], ⟨126, true, (24433/200000)⟩⟩, ⟨.polynomial 13, [47, 0, 41, 55, 44, 52, 16], ⟨256, true, (52507/500000)⟩⟩, ⟨.polynomial 14, [53, 10, 49, 47, 52, 44, 22], ⟨468, true, (145309/1000000)⟩⟩, ⟨.polynomial 15, [1, 11, 50, 46, 51, 45, 23], ⟨568, true, (74901/500000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (74901/500000)⟩, ⟨468, true, (145309/1000000)⟩, ⟨256, true, (52507/500000)⟩, ⟨126, true, (24433/200000)⟩, ⟨168, true, (36771/250000)⟩, ⟨16, true, (36641/250000)⟩, ⟨127, true, (86697/500000)⟩, ⟨17, true, (21391/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 40, 56, 62, 70, 43, 29], ⟨257, true, (25837/250000)⟩⟩, ⟨.polynomial 17, [66, 6, 47], ⟨13, true, (83141/250000)⟩⟩, ⟨.polynomial 18, [64, 9, 42], ⟨15, true, (58591/200000)⟩⟩, ⟨.polynomial 19, [58, 54, 4], ⟨248, true, (331309/1000000)⟩⟩, ⟨.polynomial 20, [3, 10, 44], ⟨125, true, (184871/500000)⟩⟩, ⟨.polynomial 21, [7, 56, 5], ⟨258, true, (43477/125000)⟩⟩, ⟨.polynomial 22, [9, 57, 10], ⟨128, true, (362249/1000000)⟩⟩, ⟨.polynomial 23, [51], ⟨134, false, (721/1000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨128, true, (362249/1000000)⟩, ⟨258, true, (43477/125000)⟩, ⟨125, true, (184871/500000)⟩, ⟨248, true, (331309/1000000)⟩, ⟨15, true, (58591/200000)⟩, ⟨13, true, (83141/250000)⟩, ⟨257, true, (25837/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [42, 59, 67, 77, 16, 64, 18], ⟨146, true, (135729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [41, 20, 24, 74, 36, 26], ⟨569, false, (65277/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [40, 55, 69, 75, 7, 57, 49], ⟨156, true, (169549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [41, 56, 70, 76, 73, 20, 48], ⟨567, true, (13069/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 23, 14, 70, 82, 10, 9], ⟨16, true, (30283/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [37, 59, 16, 71, 7, 26, 52], ⟨568, true, (83663/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [35, 15, 65, 69, 70, 7], ⟨126, true, (64951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [31, 55, 56, 58, 71, 10], ⟨127, true, (11199/62500)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (11199/62500)⟩, ⟨126, true, (64951/500000)⟩, ⟨568, true, (83663/500000)⟩, ⟨16, true, (30283/200000)⟩, ⟨567, true, (13069/125000)⟩, ⟨156, true, (169549/500000)⟩, ⟨569, false, (65277/100000)⟩, ⟨146, true, (135729/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 51, 52, 4, 13, 3, 76], ⟨17, true, (129809/1000000)⟩⟩, ⟨.polynomial 24, [82, 4, 63], ⟨13, true, (67483/200000)⟩⟩, ⟨.polynomial 25, [80, 1, 58], ⟨15, true, (315809/1000000)⟩⟩, ⟨.polynomial 26, [18, 3, 59], ⟨125, true, (93883/250000)⟩⟩, ⟨.polynomial 27, [22, 71, 6], ⟨258, true, (18267/50000)⟩⟩, ⟨.polynomial 28, [6, 72, 25], ⟨128, true, (184993/500000)⟩⟩, ⟨.polynomial 1, [92, 18, 90, 78, 42], ⟨24, true, (108133/500000)⟩⟩, ⟨.polynomial 3, [5, 71, 87, 72, 56], ⟨138, true, (44137/200000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (44137/200000)⟩, ⟨24, true, (108133/500000)⟩, ⟨128, true, (184993/500000)⟩, ⟨258, true, (18267/50000)⟩, ⟨125, true, (93883/250000)⟩, ⟨15, true, (315809/1000000)⟩, ⟨13, true, (67483/200000)⟩, ⟨17, true, (129809/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨138, true, (44137/200000)⟩, ⟨24, true, (108133/500000)⟩, ⟨128, true, (184993/500000)⟩, ⟨258, true, (18267/50000)⟩, ⟨125, true, (93883/250000)⟩, ⟨15, true, (315809/1000000)⟩, ⟨13, true, (67483/200000)⟩, ⟨156, true, (169549/500000)⟩, ⟨569, false, (65277/100000)⟩, ⟨146, true, (135729/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨248, true, (331309/1000000)⟩, ⟨357, true, (77071/500000)⟩, ⟨356, true, (77071/500000)⟩, ⟨145, false, (117007553979/250000000000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨248, false, (160056267311/250000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨234, false, (162030637329/250000000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨13, false, (328036477047/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16, 20, 33, 35, 40, 42, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 92, 93, 94, 95] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 29, [42, 0, 40, 39, 10], ⟨358, true, (108101/1000000)⟩⟩, ⟨.polynomial 5, [46, 35, 12, 37, 20], ⟨148, true, (269/1250)⟩⟩, ⟨.polynomial 7, [8, 38, 7, 43, 17], ⟨14, true, (150187/500000)⟩⟩, ⟨.polynomial 9, [48, 35, 7, 36, 17], ⟨127, true, (36067/200000)⟩⟩, ⟨.polynomial 10, [10, 48, 42, 5, 57, 49, 26], ⟨16, true, (38947/250000)⟩⟩, ⟨.polynomial 12, [46, 60, 2, 52, 11, 49, 32], ⟨126, true, (5341/40000)⟩⟩, ⟨.polynomial 13, [48, 0, 42, 53, 45, 50, 16], ⟨256, true, (128701/1000000)⟩⟩, ⟨.polynomial 30, [48, 50, 16, 53, 45, 18, 23], ⟨346, true, (63663/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (63663/500000)⟩, ⟨256, true, (128701/1000000)⟩, ⟨126, true, (5341/40000)⟩, ⟨16, true, (38947/250000)⟩, ⟨127, true, (36067/200000)⟩, ⟨14, true, (150187/500000)⟩, ⟨148, true, (269/1250)⟩, ⟨358, true, (108101/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [9, 46, 52, 14, 63, 49, 28], ⟨46, true, (153909/1000000)⟩⟩, ⟨.polynomial 14, [53, 9, 52, 50, 20, 47, 29], ⟨468, true, (153669/1000000)⟩⟩, ⟨.polynomial 16, [11, 42, 55, 61, 66, 45, 33], ⟨257, true, (52037/500000)⟩⟩, ⟨.polynomial 32, [9, 0, 13, 46, 22, 43, 29], ⟨578, true, (50093/500000)⟩⟩, ⟨.polynomial 33, [11, 7, 62, 50, 64, 19, 38], ⟨168, true, (162399/1000000)⟩⟩, ⟨.polynomial 34, [47, 9, 16, 46, 24, 45, 32], ⟨178, true, (61839/500000)⟩⟩, ⟨.polynomial 35, [56, 1, 50, 51, 53, 4, 24], ⟨568, true, (89451/500000)⟩⟩, ⟨.polynomial 36, [68, 6, 7], ⟨34, true, (74847/200000)⟩⟩]
def state6 : List Endpoint := [⟨34, true, (74847/200000)⟩, ⟨568, true, (89451/500000)⟩, ⟨178, true, (61839/500000)⟩, ⟨168, true, (162399/1000000)⟩, ⟨578, true, (50093/500000)⟩, ⟨257, true, (52037/500000)⟩, ⟨468, true, (153669/1000000)⟩, ⟨46, true, (153909/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 17, [69, 11, 54], ⟨13, true, (85447/250000)⟩⟩, ⟨.polynomial 19, [61, 60, 7], ⟨248, true, (339669/1000000)⟩⟩, ⟨.polynomial 20, [7, 14, 50], ⟨125, true, (377409/1000000)⟩⟩, ⟨.polynomial 21, [12, 62, 4], ⟨258, true, (400603/1000000)⟩⟩, ⟨.polynomial 22, [14, 63, 7], ⟨128, true, (97231/250000)⟩⟩, ⟨.polynomial 37, [53, 9, 7], ⟨158, true, (4951/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [50, 65, 70, 77, 19, 67, 20], ⟨146, true, (14649/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [48, 61, 18, 76, 7, 64], ⟨346, true, (16057/125000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (16057/125000)⟩, ⟨146, true, (14649/50000)⟩, ⟨158, true, (4951/15625)⟩, ⟨128, true, (97231/250000)⟩, ⟨258, true, (400603/1000000)⟩, ⟨125, true, (377409/1000000)⟩, ⟨248, true, (339669/1000000)⟩, ⟨13, true, (85447/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 61, 72, 77, 29, 63, 2], ⟨156, true, (178809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 62, 73, 78, 76, 37, 13], ⟨567, true, (10591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 39, 19, 73, 82, 9, 31], ⟨16, true, (81707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [47, 65, 21, 74, 7, 26, 5], ⟨568, true, (179163/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [45, 18, 71, 72, 73, 7], ⟨126, true, (133777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 61, 62, 64, 74, 10], ⟨127, true, (45177/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 59, 60, 4, 35, 3, 79], ⟨17, true, (5391/40000)⟩⟩, ⟨.polynomial 38, [84, 22, 7], ⟨34, true, (75073/200000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (75073/200000)⟩, ⟨17, true, (5391/40000)⟩, ⟨127, true, (45177/250000)⟩, ⟨126, true, (133777/1000000)⟩, ⟨568, true, (179163/1000000)⟩, ⟨16, true, (81707/500000)⟩, ⟨567, true, (10591/100000)⟩, ⟨156, true, (178809/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨34, true, (75073/200000)⟩, ⟨17, true, (5391/40000)⟩, ⟨127, true, (45177/250000)⟩, ⟨126, true, (133777/1000000)⟩, ⟨568, true, (179163/1000000)⟩, ⟨16, true, (81707/500000)⟩, ⟨156, true, (178809/500000)⟩, ⟨146, true, (14649/50000)⟩, ⟨248, true, (339669/1000000)⟩, ⟨168, true, (162399/1000000)⟩, ⟨257, true, (52037/500000)⟩, ⟨256, true, (128701/1000000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨145, false, (117007553979/250000000000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 14, 19, 21, 25, 40, 42, 45, 46, 47, 48, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [51, 5, 36], ⟨13, true, (174707/500000)⟩⟩, ⟨.polynomial 25, [50, 2, 31], ⟨15, true, (12831/40000)⟩⟩, ⟨.polynomial 26, [12, 4, 32], ⟨125, true, (188891/500000)⟩⟩, ⟨.polynomial 27, [14, 44, 7], ⟨258, true, (12527/31250)⟩⟩, ⟨.polynomial 28, [7, 45, 13], ⟨128, true, (48647/125000)⟩⟩, ⟨.polynomial 1, [59, 13, 57, 48, 22], ⟨24, true, (54301/250000)⟩⟩, ⟨.polynomial 3, [5, 44, 56, 45, 31], ⟨138, true, (44411/200000)⟩⟩, ⟨.polynomial 29, [47, 0, 45, 44, 20], ⟨358, true, (108343/1000000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (108343/1000000)⟩, ⟨138, true, (44411/200000)⟩, ⟨24, true, (54301/250000)⟩, ⟨128, true, (48647/125000)⟩, ⟨258, true, (12527/31250)⟩, ⟨125, true, (188891/500000)⟩, ⟨15, true, (12831/40000)⟩, ⟨13, true, (174707/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [51, 40, 16, 42, 27], ⟨148, true, (218737/1000000)⟩⟩, ⟨.polynomial 7, [8, 43, 7, 48, 25], ⟨14, true, (307237/1000000)⟩⟩, ⟨.polynomial 9, [53, 40, 7, 41, 25], ⟨127, true, (90391/500000)⟩⟩, ⟨.polynomial 39, [48, 64, 9, 56, 10, 22, 35], ⟨126, true, (142833/1000000)⟩⟩, ⟨.polynomial 13, [52, 0, 46, 57, 49, 54, 25], ⟨256, true, (16293/125000)⟩⟩, ⟨.polynomial 30, [52, 54, 20, 57, 49, 21, 30], ⟨346, true, (130679/1000000)⟩⟩, ⟨.polynomial 31, [8, 50, 56, 13, 67, 53, 34], ⟨46, true, (155743/1000000)⟩⟩, ⟨.polynomial 14, [57, 8, 56, 54, 23, 51, 35], ⟨468, true, (155049/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (155049/1000000)⟩, ⟨46, true, (155743/1000000)⟩, ⟨346, true, (130679/1000000)⟩, ⟨256, true, (16293/125000)⟩, ⟨126, true, (142833/1000000)⟩, ⟨127, true, (90391/500000)⟩, ⟨14, true, (307237/1000000)⟩, ⟨148, true, (218737/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [10, 46, 59, 65, 70, 49, 38], ⟨257, true, (10419/100000)⟩⟩, ⟨.polynomial 40, [17, 47, 56, 66, 16, 50, 39], ⟨357, true, (15547/100000)⟩⟩, ⟨.polynomial 32, [9, 1, 13, 51, 26, 48, 36], ⟨578, true, (51783/500000)⟩⟩, ⟨.polynomial 33, [11, 24, 67, 55, 69, 25, 43], ⟨168, true, (169309/1000000)⟩⟩, ⟨.polynomial 34, [52, 9, 16, 51, 28, 50, 39], ⟨178, true, (12993/100000)⟩⟩, ⟨.polynomial 35, [61, 1, 55, 56, 58, 5, 34], ⟨568, true, (45287/250000)⟩⟩, ⟨.polynomial 36, [73, 7, 8], ⟨34, true, (189711/500000)⟩⟩, ⟨.polynomial 19, [65, 64, 7], ⟨248, true, (341049/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (341049/1000000)⟩, ⟨34, true, (189711/500000)⟩, ⟨568, true, (45287/250000)⟩, ⟨178, true, (12993/100000)⟩, ⟨168, true, (169309/1000000)⟩, ⟨578, true, (51783/500000)⟩, ⟨357, true, (15547/100000)⟩, ⟨257, true, (10419/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [7, 13, 54], ⟨125, true, (94493/250000)⟩⟩, ⟨.polynomial 21, [12, 66, 3], ⟨258, true, (101123/250000)⟩⟩, ⟨.polynomial 22, [14, 67, 6], ⟨128, true, (202571/500000)⟩⟩, ⟨.polynomial 37, [57, 8, 6], ⟨158, true, (10203/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [54, 69, 74, 81, 18, 71, 19], ⟨146, true, (74119/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [52, 64, 75, 80, 27, 66, 1], ⟨156, true, (362527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [53, 65, 76, 81, 79, 12, 11], ⟨567, true, (267/2500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 45, 18, 76, 85, 30, 29], ⟨16, true, (165903/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (165903/1000000)⟩, ⟨567, true, (267/2500)⟩, ⟨156, true, (362527/1000000)⟩, ⟨146, true, (74119/250000)⟩, ⟨158, true, (10203/31250)⟩, ⟨128, true, (202571/500000)⟩, ⟨258, true, (101123/250000)⟩, ⟨125, true, (94493/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 68, 20, 77, 6, 24, 4], ⟨568, true, (181253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [48, 63, 64, 66, 76, 8], ⟨127, true, (9041/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [46, 61, 62, 3, 32, 2, 81], ⟨17, true, (135837/1000000)⟩⟩, ⟨.polynomial 24, [86, 3, 71], ⟨13, true, (351903/1000000)⟩⟩, ⟨.polynomial 25, [85, 1, 66], ⟨15, true, (321837/1000000)⟩⟩, ⟨.polynomial 26, [20, 3, 67], ⟨125, true, (37801/100000)⟩⟩, ⟨.polynomial 27, [25, 79, 5], ⟨258, true, (404597/1000000)⟩⟩, ⟨.polynomial 1, [93, 15, 91, 82, 56], ⟨24, true, (217359/1000000)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (217359/1000000)⟩, ⟨258, true, (404597/1000000)⟩, ⟨125, true, (37801/100000)⟩, ⟨15, true, (321837/1000000)⟩, ⟨13, true, (351903/1000000)⟩, ⟨17, true, (135837/1000000)⟩, ⟨127, true, (9041/50000)⟩, ⟨568, true, (181253/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨24, true, (217359/1000000)⟩, ⟨258, true, (404597/1000000)⟩, ⟨125, true, (37801/100000)⟩, ⟨15, true, (321837/1000000)⟩, ⟨13, true, (351903/1000000)⟩, ⟨16, true, (165903/1000000)⟩, ⟨156, true, (362527/1000000)⟩, ⟨146, true, (74119/250000)⟩, ⟨128, true, (202571/500000)⟩, ⟨248, true, (341049/1000000)⟩, ⟨34, true, (189711/500000)⟩, ⟨256, true, (16293/125000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨145, false, (117007553979/250000000000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 8, 10, 11, 13, 16, 17, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [4, 38, 50, 39, 25], ⟨138, true, (222339/1000000)⟩⟩, ⟨.polynomial 29, [41, 0, 39, 38, 14], ⟨358, true, (108393/1000000)⟩⟩, ⟨.polynomial 5, [45, 34, 11, 36, 21], ⟨148, true, (5483/25000)⟩⟩, ⟨.polynomial 7, [7, 37, 6, 42, 19], ⟨14, true, (7717/25000)⟩⟩, ⟨.polynomial 9, [47, 34, 6, 35, 19], ⟨127, true, (180827/1000000)⟩⟩, ⟨.polynomial 39, [42, 58, 8, 50, 9, 16, 29], ⟨126, true, (17997/125000)⟩⟩, ⟨.polynomial 13, [46, 0, 40, 51, 43, 48, 19], ⟨256, true, (65273/500000)⟩⟩, ⟨.polynomial 30, [46, 48, 14, 51, 43, 16, 24], ⟨346, true, (65613/500000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (65613/500000)⟩, ⟨256, true, (65273/500000)⟩, ⟨126, true, (17997/125000)⟩, ⟨127, true, (180827/1000000)⟩, ⟨14, true, (7717/25000)⟩, ⟨148, true, (5483/25000)⟩, ⟨358, true, (108393/1000000)⟩, ⟨138, true, (222339/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [8, 44, 50, 12, 61, 47, 28], ⟨46, true, (78059/500000)⟩⟩, ⟨.polynomial 14, [51, 8, 50, 48, 18, 45, 29], ⟨468, true, (31057/200000)⟩⟩, ⟨.polynomial 16, [10, 40, 53, 59, 64, 43, 32], ⟨257, true, (104209/1000000)⟩⟩, ⟨.polynomial 40, [21, 41, 50, 60, 15, 44, 33], ⟨357, true, (3907/25000)⟩⟩, ⟨.polynomial 32, [9, 1, 20, 45, 21, 42, 30], ⟨578, true, (26371/250000)⟩⟩, ⟨.polynomial 33, [11, 18, 61, 49, 63, 19, 37], ⟨168, true, (171197/1000000)⟩⟩, ⟨.polynomial 34, [46, 9, 15, 45, 23, 44, 33], ⟨178, true, (130657/1000000)⟩⟩, ⟨.polynomial 35, [55, 1, 49, 50, 52, 5, 28], ⟨568, true, (181657/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (181657/1000000)⟩, ⟨178, true, (130657/1000000)⟩, ⟨168, true, (171197/1000000)⟩, ⟨578, true, (26371/250000)⟩, ⟨357, true, (3907/25000)⟩, ⟨257, true, (104209/1000000)⟩, ⟨468, true, (31057/200000)⟩, ⟨46, true, (78059/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [67, 7, 8], ⟨34, true, (47543/125000)⟩⟩, ⟨.polynomial 19, [59, 58, 7], ⟨248, true, (68257/200000)⟩⟩, ⟨.polynomial 20, [7, 13, 48], ⟨125, true, (94509/250000)⟩⟩, ⟨.polynomial 21, [12, 60, 3], ⟨258, true, (405203/1000000)⟩⟩, ⟨.polynomial 22, [14, 61, 6], ⟨128, true, (408173/1000000)⟩⟩, ⟨.polynomial 37, [51, 8, 6], ⟨158, true, (329141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [48, 63, 68, 75, 18, 65, 19], ⟨146, true, (297113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [46, 58, 69, 74, 26, 60, 1], ⟨156, true, (45461/125000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (45461/125000)⟩, ⟨146, true, (297113/1000000)⟩, ⟨158, true, (329141/1000000)⟩, ⟨128, true, (408173/1000000)⟩, ⟨258, true, (405203/1000000)⟩, ⟨125, true, (94509/250000)⟩, ⟨248, true, (68257/200000)⟩, ⟨34, true, (47543/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [47, 59, 70, 75, 73, 12, 11], ⟨567, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [46, 39, 18, 70, 79, 29, 28], ⟨16, true, (83269/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [46, 62, 20, 71, 6, 24, 4], ⟨568, true, (36353/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [42, 57, 58, 60, 70, 8], ⟨127, true, (180833/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [40, 55, 56, 3, 31, 2, 75], ⟨17, true, (136079/1000000)⟩⟩, ⟨.polynomial 24, [80, 3, 65], ⟨13, true, (176269/500000)⟩⟩, ⟨.polynomial 25, [79, 1, 60], ⟨15, true, (322079/1000000)⟩⟩, ⟨.polynomial 26, [20, 3, 61], ⟨125, true, (189021/500000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (189021/500000)⟩, ⟨15, true, (322079/1000000)⟩, ⟨13, true, (176269/500000)⟩, ⟨17, true, (136079/1000000)⟩, ⟨127, true, (180833/1000000)⟩, ⟨568, true, (36353/200000)⟩, ⟨16, true, (83269/500000)⟩, ⟨567, true, (21463/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨125, true, (189021/500000)⟩, ⟨15, true, (322079/1000000)⟩, ⟨13, true, (176269/500000)⟩, ⟨568, true, (36353/200000)⟩, ⟨16, true, (83269/500000)⟩, ⟨156, true, (45461/125000)⟩, ⟨146, true, (297113/1000000)⟩, ⟨128, true, (408173/1000000)⟩, ⟨248, true, (68257/200000)⟩, ⟨34, true, (47543/125000)⟩, ⟨256, true, (65273/500000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨145, false, (117007553979/250000000000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 5, 6, 8, 9, 11, 14, 15, 25, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [10, 40, 3], ⟨258, true, (405311/1000000)⟩⟩, ⟨.polynomial 1, [54, 9, 52, 43, 17], ⟨24, true, (43477/200000)⟩⟩, ⟨.polynomial 3, [4, 39, 51, 40, 26], ⟨138, true, (222411/1000000)⟩⟩, ⟨.polynomial 29, [42, 0, 40, 39, 15], ⟨358, true, (54203/500000)⟩⟩, ⟨.polynomial 5, [46, 35, 12, 37, 22], ⟨148, true, (10971/50000)⟩⟩, ⟨.polynomial 7, [7, 38, 6, 43, 20], ⟨14, true, (309031/1000000)⟩⟩, ⟨.polynomial 9, [48, 35, 6, 36, 20], ⟨127, true, (90417/500000)⟩⟩, ⟨.polynomial 39, [43, 59, 8, 51, 9, 17, 30], ⟨126, true, (72089/500000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (72089/500000)⟩, ⟨127, true, (90417/500000)⟩, ⟨14, true, (309031/1000000)⟩, ⟨148, true, (10971/50000)⟩, ⟨358, true, (54203/500000)⟩, ⟨138, true, (222411/1000000)⟩, ⟨24, true, (43477/200000)⟩, ⟨258, true, (405311/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [47, 0, 41, 52, 44, 49, 20], ⟨256, true, (130581/1000000)⟩⟩, ⟨.polynomial 30, [47, 49, 15, 52, 44, 17, 25], ⟨346, true, (32831/250000)⟩⟩, ⟨.polynomial 31, [8, 45, 51, 12, 62, 48, 29], ⟨46, true, (156211/1000000)⟩⟩, ⟨.polynomial 14, [52, 8, 51, 49, 19, 46, 30], ⟨468, true, (2427/15625)⟩⟩, ⟨.polynomial 16, [10, 41, 54, 60, 65, 44, 33], ⟨257, true, (26053/250000)⟩⟩, ⟨.polynomial 40, [22, 42, 51, 61, 15, 45, 34], ⟨357, true, (156473/1000000)⟩⟩, ⟨.polynomial 32, [9, 1, 21, 46, 22, 43, 31], ⟨578, true, (21169/200000)⟩⟩, ⟨.polynomial 33, [11, 19, 62, 50, 64, 20, 38], ⟨168, true, (3433/20000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (3433/20000)⟩, ⟨578, true, (21169/200000)⟩, ⟨357, true, (156473/1000000)⟩, ⟨257, true, (26053/250000)⟩, ⟨468, true, (2427/15625)⟩, ⟨46, true, (156211/1000000)⟩, ⟨346, true, (32831/250000)⟩, ⟨256, true, (130581/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [47, 9, 15, 46, 24, 45, 34], ⟨178, true, (16349/125000)⟩⟩, ⟨.polynomial 35, [56, 1, 50, 51, 53, 5, 29], ⟨568, true, (181769/1000000)⟩⟩, ⟨.polynomial 36, [68, 7, 8], ⟨34, true, (76107/200000)⟩⟩, ⟨.polynomial 19, [60, 59, 7], ⟨248, true, (21333/62500)⟩⟩, ⟨.polynomial 20, [7, 13, 49], ⟨125, true, (189023/500000)⟩⟩, ⟨.polynomial 21, [12, 61, 3], ⟨258, true, (8107/20000)⟩⟩, ⟨.polynomial 22, [14, 62, 6], ⟨128, true, (102207/250000)⟩⟩, ⟨.polynomial 37, [52, 8, 6], ⟨158, true, (329637/1000000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (329637/1000000)⟩, ⟨128, true, (102207/250000)⟩, ⟨258, true, (8107/20000)⟩, ⟨125, true, (189023/500000)⟩, ⟨248, true, (21333/62500)⟩, ⟨34, true, (76107/200000)⟩, ⟨568, true, (181769/1000000)⟩, ⟨178, true, (16349/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [49, 64, 69, 76, 18, 66, 19], ⟨146, true, (148621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [47, 59, 70, 75, 26, 61, 1], ⟨156, true, (90983/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [48, 60, 71, 76, 74, 12, 11], ⟨567, true, (5371/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 40, 18, 71, 80, 29, 28], ⟨16, true, (166691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [47, 63, 20, 72, 6, 24, 4], ⟨568, true, (36373/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 58, 59, 61, 71, 8], ⟨127, true, (36167/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [41, 56, 57, 3, 31, 2, 76], ⟨17, true, (27227/200000)⟩⟩, ⟨.polynomial 24, [81, 3, 66], ⟨13, true, (352691/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (352691/1000000)⟩, ⟨17, true, (27227/200000)⟩, ⟨127, true, (36167/200000)⟩, ⟨568, true, (36373/200000)⟩, ⟨16, true, (166691/1000000)⟩, ⟨567, true, (5371/50000)⟩, ⟨156, true, (90983/250000)⟩, ⟨146, true, (148621/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (352691/1000000)⟩, ⟨17, true, (27227/200000)⟩, ⟨127, true, (36167/200000)⟩, ⟨568, true, (36373/200000)⟩, ⟨16, true, (166691/1000000)⟩, ⟨156, true, (90983/250000)⟩, ⟨146, true, (148621/500000)⟩, ⟨128, true, (102207/250000)⟩, ⟨248, true, (21333/62500)⟩, ⟨34, true, (76107/200000)⟩, ⟨256, true, (130581/1000000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨135, false, (872709/1000000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨34, false, (162945984029/200000000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨345, true, (127291/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 9, 12, 13, 23, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [47, 1, 28], ⟨15, true, (64427/200000)⟩⟩, ⟨.polynomial 27, [11, 40, 4], ⟨258, true, (202723/500000)⟩⟩, ⟨.polynomial 1, [54, 10, 52, 43, 17], ⟨24, true, (21739/100000)⟩⟩, ⟨.polynomial 3, [3, 39, 51, 40, 26], ⟨138, true, (222429/1000000)⟩⟩, ⟨.polynomial 29, [42, 0, 40, 39, 16], ⟨358, true, (108409/1000000)⟩⟩, ⟨.polynomial 5, [46, 35, 13, 37, 22], ⟨148, true, (219439/1000000)⟩⟩, ⟨.polynomial 7, [6, 38, 5, 43, 20], ⟨14, true, (154557/500000)⟩⟩, ⟨.polynomial 39, [42, 58, 6, 50, 7, 17, 29], ⟨126, true, (144221/1000000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (144221/1000000)⟩, ⟨14, true, (154557/500000)⟩, ⟨148, true, (219439/1000000)⟩, ⟨358, true, (108409/1000000)⟩, ⟨138, true, (222429/1000000)⟩, ⟨24, true, (21739/100000)⟩, ⟨258, true, (202723/500000)⟩, ⟨15, true, (64427/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [46, 0, 40, 51, 43, 48, 20], ⟨256, true, (130589/1000000)⟩⟩, ⟨.polynomial 30, [46, 48, 15, 51, 43, 17, 24], ⟨346, true, (131343/1000000)⟩⟩, ⟨.polynomial 31, [7, 44, 50, 10, 61, 47, 28], ⟨46, true, (78117/500000)⟩⟩, ⟨.polynomial 14, [51, 7, 50, 48, 19, 45, 29], ⟨468, true, (155337/1000000)⟩⟩, ⟨.polynomial 16, [9, 40, 53, 59, 64, 43, 32], ⟨257, true, (104213/1000000)⟩⟩, ⟨.polynomial 40, [22, 41, 50, 60, 13, 44, 33], ⟨357, true, (31303/200000)⟩⟩, ⟨.polynomial 32, [8, 1, 21, 45, 22, 42, 30], ⟨578, true, (105921/1000000)⟩⟩, ⟨.polynomial 33, [10, 19, 61, 49, 63, 20, 37], ⟨168, true, (171747/1000000)⟩⟩]
def state23 : List Endpoint := [⟨168, true, (171747/1000000)⟩, ⟨578, true, (105921/1000000)⟩, ⟨357, true, (31303/200000)⟩, ⟨257, true, (104213/1000000)⟩, ⟨468, true, (155337/1000000)⟩, ⟨46, true, (78117/500000)⟩, ⟨346, true, (131343/1000000)⟩, ⟨256, true, (130589/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [46, 18, 14, 45, 24, 44, 33], ⟨178, true, (65409/500000)⟩⟩, ⟨.polynomial 36, [66, 6, 7], ⟨34, true, (380577/1000000)⟩⟩, ⟨.polynomial 19, [58, 57, 6], ⟨248, true, (341337/1000000)⟩⟩, ⟨.polynomial 21, [10, 58, 22], ⟨258, true, (202727/500000)⟩⟩, ⟨.polynomial 22, [12, 59, 4], ⟨128, true, (51121/125000)⟩⟩, ⟨.polynomial 37, [49, 6, 4], ⟨158, true, (329739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [46, 61, 66, 73, 15, 63, 16], ⟨146, true, (29727/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [44, 56, 67, 72, 22, 58, 1], ⟨156, true, (181993/500000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (181993/500000)⟩, ⟨146, true, (29727/100000)⟩, ⟨158, true, (329739/1000000)⟩, ⟨128, true, (51121/125000)⟩, ⟨258, true, (202727/500000)⟩, ⟨248, true, (341337/1000000)⟩, ⟨34, true, (380577/1000000)⟩, ⟨178, true, (65409/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [45, 57, 68, 73, 71, 10, 9], ⟨567, true, (53721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [44, 38, 16, 68, 77, 25, 24], ⟨16, true, (166727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [44, 60, 18, 69, 6, 21, 4], ⟨568, true, (181897/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 52, 53, 2, 26, 1, 72], ⟨17, true, (34037/250000)⟩⟩, ⟨.polynomial 24, [77, 2, 62], ⟨13, true, (352727/1000000)⟩⟩, ⟨.polynomial 25, [76, 1, 57], ⟨15, true, (80537/250000)⟩⟩, ⟨.polynomial 27, [21, 69, 3], ⟨258, true, (202743/500000)⟩⟩, ⟨.polynomial 1, [83, 12, 81, 72, 46], ⟨24, true, (217391/1000000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (217391/1000000)⟩, ⟨258, true, (202743/500000)⟩, ⟨15, true, (80537/250000)⟩, ⟨13, true, (352727/1000000)⟩, ⟨17, true, (34037/250000)⟩, ⟨568, true, (181897/1000000)⟩, ⟨16, true, (166727/1000000)⟩, ⟨567, true, (53721/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [3, 68, 80, 69, 55], ⟨138, true, (222433/1000000)⟩⟩, ⟨.polynomial 29, [71, 0, 69, 68, 45], ⟨358, true, (10841/100000)⟩⟩, ⟨.polynomial 5, [75, 64, 15, 66, 51], ⟨148, true, (109721/500000)⟩⟩, ⟨.polynomial 7, [6, 67, 5, 72, 49], ⟨14, true, (309133/1000000)⟩⟩, ⟨.polynomial 39, [71, 87, 6, 79, 7, 27, 58], ⟨126, true, (144231/1000000)⟩⟩, ⟨.polynomial 13, [75, 0, 69, 80, 72, 77, 49], ⟨256, true, (130591/1000000)⟩⟩, ⟨.polynomial 30, [75, 77, 15, 80, 72, 19, 53], ⟨346, true, (131347/1000000)⟩⟩, ⟨.polynomial 31, [7, 73, 79, 10, 90, 76, 57], ⟨46, true, (156239/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (156239/1000000)⟩, ⟨346, true, (131347/1000000)⟩, ⟨256, true, (130591/1000000)⟩, ⟨126, true, (144231/1000000)⟩, ⟨14, true, (309133/1000000)⟩, ⟨148, true, (109721/500000)⟩, ⟨358, true, (10841/100000)⟩, ⟨138, true, (222433/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨46, true, (156239/1000000)⟩, ⟨346, true, (131347/1000000)⟩, ⟨256, true, (130591/1000000)⟩, ⟨126, true, (144231/1000000)⟩, ⟨14, true, (309133/1000000)⟩, ⟨148, true, (109721/500000)⟩, ⟨358, true, (10841/100000)⟩, ⟨138, true, (222433/1000000)⟩, ⟨24, true, (217391/1000000)⟩, ⟨258, true, (202743/500000)⟩, ⟨15, true, (80537/250000)⟩, ⟨13, true, (352727/1000000)⟩, ⟨16, true, (166727/1000000)⟩, ⟨156, true, (181993/500000)⟩, ⟨128, true, (51121/125000)⟩, ⟨248, true, (341337/1000000)⟩, ⟨34, true, (380577/1000000)⟩, ⟨257, true, (104213/1000000)⟩, ⟨127, true, (36167/200000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨128, false, (103602420307/125000000000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨245, false, (164861833837/250000000000)⟩, ⟨123, false, (656007282843/1000000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨35, false, (872709/1000000)⟩, ⟨28, false, (120163746351/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (268010752153/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (66502648117/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (325570661647/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 19, 21, 22, 27, 42, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 14, [45, 7, 44, 43, 15, 40, 25], ⟨468, true, (155339/1000000)⟩⟩, ⟨.polynomial 40, [17, 35, 44, 53, 12, 38, 28], ⟨357, true, (6261/40000)⟩⟩, ⟨.polynomial 32, [7, 19, 16, 39, 17, 36, 25], ⟨578, true, (105937/1000000)⟩⟩, ⟨.polynomial 33, [9, 15, 54, 43, 56, 16, 32], ⟨168, true, (171769/1000000)⟩⟩, ⟨.polynomial 34, [40, 22, 13, 39, 19, 38, 28], ⟨178, true, (16353/125000)⟩⟩, ⟨.polynomial 36, [59, 5, 6], ⟨34, true, (190293/500000)⟩⟩, ⟨.polynomial 19, [51, 50, 5], ⟨248, true, (341339/1000000)⟩⟩, ⟨.polynomial 22, [10, 51, 3], ⟨128, true, (409/1000)⟩⟩]
def state27 : List Endpoint := [⟨128, true, (409/1000)⟩, ⟨248, true, (341339/1000000)⟩, ⟨34, true, (190293/500000)⟩, ⟨178, true, (16353/125000)⟩, ⟨168, true, (171769/1000000)⟩, ⟨578, true, (105937/1000000)⟩, ⟨357, true, (6261/40000)⟩, ⟨468, true, (155339/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [42, 5, 3], ⟨158, true, (329761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [39, 53, 58, 64, 13, 55, 14], ⟨146, true, (11891/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [38, 49, 59, 64, 20, 51, 1], ⟨156, true, (181999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [39, 50, 60, 65, 63, 9, 8], ⟨567, true, (107447/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [38, 33, 14, 60, 68, 23, 22], ⟨16, true, (10421/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 44, 45, 1, 23, 0, 63], ⟨17, true, (136151/1000000)⟩⟩, ⟨.polynomial 24, [68, 1, 54], ⟨13, true, (11023/31250)⟩⟩, ⟨.polynomial 25, [67, 1, 49], ⟨15, true, (322151/1000000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (322151/1000000)⟩, ⟨13, true, (11023/31250)⟩, ⟨17, true, (136151/1000000)⟩, ⟨16, true, (10421/62500)⟩, ⟨567, true, (107447/1000000)⟩, ⟨156, true, (181999/500000)⟩, ⟨146, true, (11891/40000)⟩, ⟨158, true, (329761/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 5, [62, 52, 9, 54, 40], ⟨148, true, (219443/1000000)⟩⟩, ⟨.polynomial 39, [58, 72, 1, 65, 2, 19, 46], ⟨126, true, (144233/1000000)⟩⟩, ⟨.polynomial 30, [61, 62, 8, 65, 58, 11, 40], ⟨346, true, (32837/250000)⟩⟩, ⟨.polynomial 31, [27, 59, 64, 4, 74, 62, 44], ⟨46, true, (1953/12500)⟩⟩, ⟨.polynomial 40, [14, 54, 63, 72, 5, 57, 47], ⟨357, true, (156527/1000000)⟩⟩, ⟨.polynomial 32, [4, 38, 13, 58, 14, 55, 44], ⟨578, true, (105941/1000000)⟩⟩, ⟨.polynomial 33, [28, 9, 73, 62, 75, 11, 51], ⟨168, true, (85887/500000)⟩⟩, ⟨.polynomial 36, [77, 3, 4], ⟨34, true, (95147/250000)⟩⟩]
def state29 : List Endpoint := [⟨34, true, (95147/250000)⟩, ⟨168, true, (85887/500000)⟩, ⟨578, true, (105941/1000000)⟩, ⟨357, true, (156527/1000000)⟩, ⟨46, true, (1953/12500)⟩, ⟨346, true, (32837/250000)⟩, ⟨126, true, (144233/1000000)⟩, ⟨148, true, (219443/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨34, true, (95147/250000)⟩, ⟨168, true, (85887/500000)⟩, ⟨578, true, (105941/1000000)⟩, ⟨357, true, (156527/1000000)⟩, ⟨126, true, (144233/1000000)⟩, ⟨148, true, (219443/1000000)⟩, ⟨15, true, (322151/1000000)⟩, ⟨13, true, (11023/31250)⟩, ⟨248, true, (341339/1000000)⟩, ⟨256, true, (130591/1000000)⟩, ⟨257, true, (104213/1000000)⟩, ⟨569, false, (65277/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (77071/500000)⟩, ⟨124, false, (218635181471/250000000000)⟩, ⟨235, false, (749001/1000000)⟩, ⟨14, false, (375883/500000)⟩, ⟨38, false, (246092264063/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (132992446021/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 6, 7, 8, 9, 17, 26, 41, 43, 44, 45, 47, 50, 51, 52, 55, 56, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 80, 81] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 22, [4, 28, 1], ⟨128, true, (409007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [18, 25, 32, 36, 34, 4, 3], ⟨567, true, (13431/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [17, 15, 11, 32, 38, 9, 8], ⟨16, true, (83369/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 21, 22, 1, 9, 0, 35], ⟨17, true, (17019/125000)⟩⟩, ⟨.polynomial 24, [39, 1, 29], ⟨13, true, (176369/500000)⟩⟩, ⟨.polynomial 40, [5, 26, 32, 38, 0, 28, 21], ⟨357, true, (9783/62500)⟩⟩, ⟨.polynomial 32, [11, 16, 5, 29, 14, 27, 20], ⟨578, true, (52971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [24, 31, 38, 42, 40, 1, 0], ⟨567, true, (107449/1000000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (107449/1000000)⟩, ⟨578, true, (52971/500000)⟩, ⟨357, true, (9783/62500)⟩, ⟨13, true, (176369/500000)⟩, ⟨17, true, (17019/125000)⟩, ⟨16, true, (83369/500000)⟩, ⟨567, true, (13431/125000)⟩, ⟨128, true, (409007/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 41, [0, 27, 26], ⟨569, true, (293449/1000000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (293449/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-341339/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-293449/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-17019/125000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (341339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((341339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (293449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((293449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (17019/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((17019/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := (p.lower_separation p.lowerP).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((7767/62500),(116869/250000)), ((30939/250000),(228057/500000)), ((569809/1000000),(872037/1000000)), ((106473/200000),(172677/200000)), ((532323/1000000),(872037/1000000)), ((266261/500000),(218929/250000)), ((447/1250),(321059/500000)), ((62139/500000),(378713/1000000)), ((181183/1000000),(128431/200000)), ((625377/1000000),(54733/62500)), ((372737/500000),1), ((17077/125000),(474047/1000000)), ((30939/250000),(537017/1000000)), ((44091/62500),1)]

def box0 : Box := [((24833/200000),(467911/1000000)), ((123723/1000000),(229093/500000)), ((142251/250000),(349/400)), ((265977/500000),(864101/1000000)), ((265673/500000),(872709/1000000)), ((266039/500000),(875843/1000000)), ((71359/200000),(643351/1000000)), ((124077/1000000),(39303/100000)), ((45073/250000),(12877/20000)), ((312187/500000),(876003/1000000)), ((186043/250000),1), ((33977/250000),(475783/1000000)), ((123723/1000000),(27181/50000)), ((140839/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24833/200000)⟩, ⟨1,1,true,(123723/1000000)⟩, ⟨2,11,true,(33977/250000)⟩, ⟨3,12,true,(123723/1000000)⟩, ⟨4,11,false,(475783/1000000)⟩, ⟨5,2,false,(349/400)⟩, ⟨5,10,true,(186043/250000)⟩, ⟨6,3,false,(864101/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24833/200000),(467911/1000000)), ((123723/1000000),(229093/500000)), ((142251/250000),(349/400)), ((265977/500000),(864101/1000000)), ((265673/500000),(872709/1000000)), ((266039/500000),(875833/1000000)), ((71359/200000),(642587/1000000)), ((62101/500000),(39303/100000)), ((181133/1000000),(12877/20000)), ((312499/500000),(875833/1000000)), ((186043/250000),1), ((33977/250000),(475783/1000000)), ((123723/1000000),(107529/200000)), ((704979/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(875833/1000000)⟩, ⟨7,13,true,(704979/1000000)⟩, ⟨8,7,true,(62101/500000)⟩, ⟨9,12,false,(107529/200000)⟩, ⟨10,6,false,(642587/1000000)⟩, ⟨11,9,false,(875833/1000000)⟩, ⟨12,8,true,(181133/1000000)⟩, ⟨13,9,true,(312499/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62101/500000),(467911/1000000)), ((123723/1000000),(228449/500000)), ((142251/250000),(872287/1000000)), ((265977/500000),(864101/1000000)), ((265673/500000),(872287/1000000)), ((266039/500000),(875833/1000000)), ((357301/1000000),(642587/1000000)), ((62101/500000),(37997/100000)), ((181133/1000000),(642801/1000000)), ((312499/500000),(875833/1000000)), ((186043/250000),1), ((33977/250000),(475783/1000000)), ((123723/1000000),(107529/200000)), ((704979/1000000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(642801/1000000)⟩, ⟨15,7,false,(37997/100000)⟩, ⟨16,1,false,(228449/500000)⟩, ⟨16,6,true,(357301/1000000)⟩, ⟨17,4,false,(349/400)⟩, ⟨18,0,true,(62101/500000)⟩, ⟨19,2,false,(872287/1000000)⟩, ⟨20,4,false,(872287/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62101/500000),(467637/1000000)), ((61871/500000),(228449/500000)), ((56951/100000),(872287/1000000)), ((266107/500000),(864101/1000000)), ((265977/500000),(872287/1000000)), ((266179/500000),(875763/1000000)), ((357301/1000000),(642587/1000000)), ((62101/500000),(37997/100000)), ((181133/1000000),(642801/1000000)), ((312499/500000),(875833/1000000)), ((186043/250000),1), ((33977/250000),(475783/1000000)), ((61871/500000),(107529/200000)), ((704979/1000000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(875763/1000000)⟩, ⟨22,12,true,(61871/500000)⟩, ⟨23,1,true,(61871/500000)⟩, ⟨24,2,true,(56951/100000)⟩, ⟨25,4,true,(265977/500000)⟩, ⟨26,5,true,(266179/500000)⟩, ⟨27,0,false,(467637/1000000)⟩, ⟨28,3,true,(266107/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124241/1000000),(467637/1000000)), ((61871/500000),(228449/500000)), ((56951/100000),(872199/1000000)), ((266107/500000),(431797/500000)), ((265977/500000),(872287/1000000)), ((266179/500000),(875763/1000000)), ((357301/1000000),(642587/1000000)), ((24851/200000),(37997/100000)), ((181133/1000000),(642801/1000000)), ((312499/500000),(875833/1000000)), ((372547/500000),1), ((13641/100000),(1483/3125)), ((61871/500000),(107529/200000)), ((705313/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(124241/1000000)⟩, ⟨2,11,true,(13641/100000)⟩, ⟨4,11,false,(1483/3125)⟩, ⟨5,2,false,(872199/1000000)⟩, ⟨5,10,true,(372547/500000)⟩, ⟨6,3,false,(431797/500000)⟩, ⟨7,13,true,(705313/1000000)⟩, ⟨8,7,true,(24851/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124241/1000000),(467637/1000000)), ((61871/500000),(228173/500000)), ((56951/100000),(872199/1000000)), ((266107/500000),(431797/500000)), ((265977/500000),(872287/1000000)), ((266179/500000),(875763/1000000)), ((357301/1000000),(642257/1000000)), ((24851/200000),(94771/250000)), ((11323/62500),(128469/200000)), ((125053/200000),(875759/1000000)), ((372547/500000),1), ((13641/100000),(1483/3125)), ((61871/500000),(537203/1000000)), ((705313/1000000),1)]
def cutGroup5 : List Cut := [⟨9,12,false,(537203/1000000)⟩, ⟨10,6,false,(642257/1000000)⟩, ⟨11,9,false,(875759/1000000)⟩, ⟨12,8,true,(11323/62500)⟩, ⟨13,9,true,(125053/200000)⟩, ⟨14,8,false,(128469/200000)⟩, ⟨15,7,false,(94771/250000)⟩, ⟨16,1,false,(228173/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24851/200000),(467637/1000000)), ((30939/250000),(228173/500000)), ((56951/100000),(87211/100000)), ((266107/500000),(431797/500000)), ((265977/500000),(87211/100000)), ((266179/500000),(87573/100000)), ((89377/250000),(642257/1000000)), ((24851/200000),(94771/250000)), ((11323/62500),(128469/200000)), ((125053/200000),(875759/1000000)), ((372547/500000),1), ((13641/100000),(1483/3125)), ((30939/250000),(537203/1000000)), ((705313/1000000),1)]
def cutGroup6 : List Cut := [⟨16,6,true,(89377/250000)⟩, ⟨17,4,false,(872199/1000000)⟩, ⟨18,0,true,(24851/200000)⟩, ⟨19,2,false,(87211/100000)⟩, ⟨20,4,false,(87211/100000)⟩, ⟨21,5,false,(87573/100000)⟩, ⟨22,12,true,(30939/250000)⟩, ⟨23,1,true,(30939/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7767/62500),(467523/1000000)), ((30939/250000),(228173/500000)), ((569717/1000000),(87211/100000)), ((532323/1000000),(431797/500000)), ((266107/500000),(87211/100000)), ((21299/40000),(87573/100000)), ((89377/250000),(642257/1000000)), ((24851/200000),(94771/250000)), ((11323/62500),(128469/200000)), ((125053/200000),(875759/1000000)), ((372547/500000),1), ((17077/125000),(474047/1000000)), ((30939/250000),(537203/1000000)), ((705313/1000000),1)]
def cutGroup7 : List Cut := [⟨24,2,true,(569717/1000000)⟩, ⟨25,4,true,(266107/500000)⟩, ⟨26,5,true,(21299/40000)⟩, ⟨27,0,false,(467523/1000000)⟩, ⟨28,3,true,(532323/1000000)⟩, ⟨0,0,true,(7767/62500)⟩, ⟨2,11,true,(17077/125000)⟩, ⟨4,11,false,(474047/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7767/62500),(467523/1000000)), ((30939/250000),(228173/500000)), ((569717/1000000),(436037/500000)), ((532323/1000000),(172677/200000)), ((266107/500000),(87211/100000)), ((21299/40000),(87573/100000)), ((89377/250000),(321059/500000)), ((62139/500000),(94771/250000)), ((11323/62500),(128469/200000)), ((125053/200000),(54733/62500)), ((372737/500000),1), ((17077/125000),(474047/1000000)), ((30939/250000),(537017/1000000)), ((44091/62500),1)]
def cutGroup8 : List Cut := [⟨5,2,false,(436037/500000)⟩, ⟨5,10,true,(372737/500000)⟩, ⟨6,3,false,(172677/200000)⟩, ⟨7,13,true,(44091/62500)⟩, ⟨8,7,true,(62139/500000)⟩, ⟨9,12,false,(537017/1000000)⟩, ⟨10,6,false,(321059/500000)⟩, ⟨11,9,false,(54733/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((7767/62500),(467523/1000000)), ((30939/250000),(228057/500000)), ((569717/1000000),(872037/1000000)), ((532323/1000000),(172677/200000)), ((266107/500000),(436037/500000)), ((21299/40000),(87573/100000)), ((447/1250),(321059/500000)), ((62139/500000),(378713/1000000)), ((181183/1000000),(128431/200000)), ((625377/1000000),(54733/62500)), ((372737/500000),1), ((17077/125000),(474047/1000000)), ((30939/250000),(537017/1000000)), ((44091/62500),1)]
def cutGroup9 : List Cut := [⟨12,8,true,(181183/1000000)⟩, ⟨13,9,true,(625377/1000000)⟩, ⟨14,8,false,(128431/200000)⟩, ⟨15,7,false,(378713/1000000)⟩, ⟨16,1,false,(228057/500000)⟩, ⟨16,6,true,(447/1250)⟩, ⟨17,4,false,(436037/500000)⟩, ⟨19,2,false,(872037/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,4,false,(872037/1000000)⟩, ⟨21,5,false,(218929/250000)⟩, ⟨24,2,true,(569809/1000000)⟩, ⟨25,4,true,(532323/1000000)⟩, ⟨26,5,true,(266261/500000)⟩, ⟨27,0,false,(116869/250000)⟩, ⟨28,3,true,(106473/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmpmm
