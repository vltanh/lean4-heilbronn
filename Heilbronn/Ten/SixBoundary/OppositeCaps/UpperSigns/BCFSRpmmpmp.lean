module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmp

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8878856289/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13079164761/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-74538651/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7424366693/2008000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1896115887031/110440000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((57581119561511/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,2,1) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨159, false, (11393109/31375000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (1278449219558399/1968781250000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (11393109/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((11393109/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (6519046461/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((6519046461/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (17697211/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((17697211/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (1278449219558399/1968781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1278449219558399/1968781250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13677789/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13677789/31375000))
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(1,[56, 168]), (-1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(1,[56, 138]), (-1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (1,[56, 18]), (-1,[58, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,3,4,1,6⟩
def clause : Clause := [[(-1,[345, 156]), (1,[135, 456]), (-1,[356, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,4,5,6,8⟩
def clause : Clause := [[(-1,[145, 168]), (1,[146, 158]), (-1,[148, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(1,[46, 678]), (-1,[67, 468]), (-1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(1,[146, 678]), (-1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,4,5,1,6⟩
def clause : Clause := [[(-1,[458, 168]), (1,[148, 568]), (-1,[468, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 4 5 7
def clause : Clause := [[(-1,[345, 67]), (-1,[457, 36]), (-1,[357, 46]), (1,[347, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 7 4 5 1 8
def clause : Clause := [[(-1,[145, 78]), (1,[158, 47]), (-1,[148, 57]), (-1,[458, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 4 5 6 8
def clause : Clause := [[(1,[456, 78]), (-1,[568, 47]), (1,[468, 57]), (-1,[458, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 4 1 6 8
def clause : Clause := [[(1,[146, 78]), (-1,[168, 47]), (-1,[468, 17]), (-1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 4 5 6 7
def clause : Clause := [[(-1,[456, 78]), (-1,[567, 48]), (1,[467, 58]), (-1,[457, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    signed_clause hs C14.terms (by simpa [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.2
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 27, 18], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [45, 38, 44, 42, 15], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [35, 28, 33, 32, 9], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 3, [33, 28, 32, 31, 7], ⟨356, true, (14089/125000)⟩⟩, ⟨.polynomial 4, [36, 25, 35, 27, 12], ⟨148, true, (17671/125000)⟩⟩, ⟨.polynomial 5, [46, 28, 42, 38, 11], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 6, [47, 24, 42, 36, 16], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 7, [46, 25, 43, 34, 6], ⟨17, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (102863/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (17671/125000)⟩, ⟨356, true, (14089/125000)⟩, ⟨358, true, (2259/20000)⟩, ⟨13, true, (54497/500000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [29, 35, 5, 28, 39, 26, 16], ⟨178, true, (95891/1000000)⟩⟩, ⟨.polynomial 9, [42, 43, 3, 33, 50, 28, 22], ⟨568, true, (6057/62500)⟩⟩, ⟨.polynomial 10, [40, 44, 47, 34, 8, 0, 22], ⟨168, true, (11529/100000)⟩⟩, ⟨.polynomial 11, [47, 3, 29], ⟨15, true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [40, 36, 1], ⟨138, true, (30129/100000)⟩⟩, ⟨.polynomial 13, [31, 30, 4], ⟨158, true, (281891/1000000)⟩⟩, ⟨.polynomial 14, [2], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 15, [38], ⟨134, false, (721/1000)⟩⟩]
def state1 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨158, true, (281891/1000000)⟩, ⟨138, true, (30129/100000)⟩, ⟨15, true, (288863/1000000)⟩, ⟨168, true, (11529/100000)⟩, ⟨568, true, (6057/62500)⟩, ⟨178, true, (95891/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [28, 41, 51, 57, 5, 47, 3], ⟨156, true, (5487/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [29, 42, 52, 58, 54, 11, 35], ⟨567, true, (10613/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [30, 43, 53, 59, 11, 46, 10], ⟨167, true, (127313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [30, 38, 12, 56, 62, 53, 52], ⟨347, true, (189991/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [31, 39, 13, 57, 6, 27], ⟨137, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [28, 4, 50, 18, 63, 7], ⟨36, true, (46673/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [29, 5, 51, 19, 8, 11], ⟨16, true, (73191/500000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (73191/500000)⟩, ⟨36, true, (46673/500000)⟩, ⟨137, false, (23551/40000)⟩, ⟨347, true, (189991/1000000)⟩, ⟨167, true, (127313/1000000)⟩, ⟨567, true, (10613/100000)⟩, ⟨156, true, (5487/15625)⟩, ⟨345, false, (153/500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [30, 6, 52, 20, 29, 24], ⟨569, false, (622959/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [31, 43, 52, 18, 56, 46, 20], ⟨478, true, (20503/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 6, 51, 54, 58, 5], ⟨346, true, (98869/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 7, 52, 55, 57, 20], ⟨356, true, (17107/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [6, 8, 53, 56, 61, 51, 50], ⟨456, true, (8061/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 9, 54, 57, 60, 24, 3], ⟨468, true, (51071/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 45, 46, 11, 18, 6, 65], ⟨17, true, (130209/1000000)⟩⟩, ⟨.polynomial 17, [8, 69, 4], ⟨34, true, (57043/200000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (57043/200000)⟩, ⟨17, true, (130209/1000000)⟩, ⟨468, true, (51071/500000)⟩, ⟨456, true, (8061/62500)⟩, ⟨356, true, (17107/125000)⟩, ⟨346, true, (98869/1000000)⟩, ⟨478, true, (20503/200000)⟩, ⟨569, false, (622959/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨34, true, (57043/200000)⟩, ⟨17, true, (130209/1000000)⟩, ⟨468, true, (51071/500000)⟩, ⟨456, true, (8061/62500)⟩, ⟨356, true, (17107/125000)⟩, ⟨346, true, (98869/1000000)⟩, ⟨167, true, (127313/1000000)⟩, ⟨156, true, (5487/15625)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨138, true, (30129/100000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨145, false, (17697211/31375000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13677789/31375000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 12, 14, 15, 16, 17, 19, 25, 26, 33, 34, 35, 38, 41, 42, 43, 44, 50, 52, 53, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 68, 73] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [35, 1, 22], ⟨15, true, (316209/1000000)⟩⟩, ⟨.polynomial 19, [30, 29, 7], ⟨137, true, (313313/1000000)⟩⟩, ⟨.polynomial 20, [38, 31, 12, 6, 19], ⟨36, true, (101303/1000000)⟩⟩, ⟨.polynomial 2, [36, 14, 34, 33, 12], ⟨358, true, (141127/1000000)⟩⟩, ⟨.polynomial 21, [4, 28, 17, 35, 12], ⟨48, true, (9367/62500)⟩⟩, ⟨.polynomial 4, [37, 29, 36, 31, 13], ⟨148, true, (217287/1000000)⟩⟩, ⟨.polynomial 5, [42, 32, 5, 39, 23], ⟨45, true, (106579/500000)⟩⟩, ⟨.polynomial 22, [37, 31, 3, 33, 21], ⟨345, true, (31383/250000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (31383/250000)⟩, ⟨45, true, (106579/500000)⟩, ⟨148, true, (217287/1000000)⟩, ⟨48, true, (9367/62500)⟩, ⟨358, true, (141127/1000000)⟩, ⟨36, true, (101303/1000000)⟩, ⟨137, true, (313313/1000000)⟩, ⟨15, true, (316209/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [18, 34, 7, 40, 25], ⟨14, true, (249223/1000000)⟩⟩, ⟨.polynomial 24, [19, 31, 8, 7, 26], ⟨17, true, (71841/500000)⟩⟩, ⟨.polynomial 25, [12, 20, 44, 42, 5, 39, 26], ⟨46, true, (60859/500000)⟩⟩, ⟨.polynomial 26, [5, 15, 22, 14, 42, 18, 20], ⟨568, true, (35109/250000)⟩⟩, ⟨.polynomial 27, [6, 24, 23, 37, 43, 34, 21], ⟨578, true, (102823/1000000)⟩⟩, ⟨.polynomial 8, [37, 11, 9, 36, 44, 35, 21], ⟨178, true, (83189/500000)⟩⟩, ⟨.polynomial 10, [44, 48, 13, 41, 24, 2, 35], ⟨168, true, (15347/100000)⟩⟩, ⟨.polynomial 28, [7, 0, 41, 42, 45, 17, 24], ⟨568, true, (2516/15625)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (2516/15625)⟩, ⟨168, true, (15347/100000)⟩, ⟨178, true, (83189/500000)⟩, ⟨578, true, (102823/1000000)⟩, ⟨568, true, (35109/250000)⟩, ⟨46, true, (60859/500000)⟩, ⟨17, true, (71841/500000)⟩, ⟨14, true, (249223/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [13, 5, 21], ⟨34, true, (32189/100000)⟩⟩, ⟨.polynomial 11, [52, 7, 39], ⟨15, true, (164841/500000)⟩⟩, ⟨.polynomial 12, [47, 45, 3], ⟨138, true, (33947/100000)⟩⟩, ⟨.polynomial 13, [41, 6, 5], ⟨158, true, (362201/1000000)⟩⟩, ⟨.polynomial 14, [2], ⟨13, true, (164841/500000)⟩⟩, ⟨.polynomial 16, [13], ⟨135, false, (218617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [42, 49, 56, 19, 13, 54, 16], ⟨146, true, (32339/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [43, 50, 57, 20, 5, 53, 3], ⟨156, true, (197881/500000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (197881/500000)⟩, ⟨146, true, (32339/125000)⟩, ⟨135, false, (218617/250000)⟩, ⟨13, true, (164841/500000)⟩, ⟨158, true, (362201/1000000)⟩, ⟨138, true, (33947/100000)⟩, ⟨15, true, (164841/500000)⟩, ⟨34, true, (32189/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [44, 51, 58, 21, 14, 22, 10], ⟨167, true, (17581/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [44, 47, 15, 60, 8, 17, 57], ⟨347, true, (196941/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [45, 48, 16, 61, 5, 4], ⟨137, false, (9087/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 49, 17, 62, 22, 51, 21], ⟨478, true, (118527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [6, 4, 57, 32, 64, 7], ⟨36, true, (53963/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [7, 51, 27, 41, 8, 11], ⟨17, true, (153183/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 5, 58, 59, 62, 4], ⟨346, true, (50603/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [4, 6, 59, 60, 23, 57, 56], ⟨456, true, (66289/500000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (66289/500000)⟩, ⟨346, true, (50603/500000)⟩, ⟨17, true, (153183/1000000)⟩, ⟨36, true, (53963/500000)⟩, ⟨478, true, (118527/1000000)⟩, ⟨137, false, (9087/15625)⟩, ⟨347, true, (196941/1000000)⟩, ⟨167, true, (17581/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 7, 60, 61, 63, 26, 4], ⟨468, true, (116957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 55, 56, 58, 16, 69, 12], ⟨37, true, (357433/1000000)⟩⟩, ⟨.polynomial 17, [5, 23, 3], ⟨34, true, (6617/20000)⟩⟩, ⟨.polynomial 18, [70, 5, 57], ⟨15, true, (339183/1000000)⟩⟩, ⟨.polynomial 30, [5, 65, 13], ⟨134, true, (226459/500000)⟩⟩, ⟨.polynomial 19, [66, 65, 12], ⟨137, true, (36181/100000)⟩⟩, ⟨.polynomial 31, [17, 66, 4, 67, 11], ⟨36, true, (54939/500000)⟩⟩, ⟨.polynomial 2, [31, 20, 70, 69, 48], ⟨358, true, (148621/1000000)⟩⟩]
def state8 : List Endpoint := [⟨358, true, (148621/1000000)⟩, ⟨36, true, (54939/500000)⟩, ⟨137, true, (36181/100000)⟩, ⟨134, true, (226459/500000)⟩, ⟨15, true, (339183/1000000)⟩, ⟨34, true, (6617/20000)⟩, ⟨37, true, (357433/1000000)⟩, ⟨468, true, (116957/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨358, true, (148621/1000000)⟩, ⟨36, true, (54939/500000)⟩, ⟨137, true, (36181/100000)⟩, ⟨134, true, (226459/500000)⟩, ⟨15, true, (339183/1000000)⟩, ⟨34, true, (6617/20000)⟩, ⟨37, true, (357433/1000000)⟩, ⟨468, true, (116957/1000000)⟩, ⟨456, true, (66289/500000)⟩, ⟨137, false, (9087/15625)⟩, ⟨347, true, (196941/1000000)⟩, ⟨146, true, (32339/125000)⟩, ⟨135, false, (218617/250000)⟩, ⟨13, true, (164841/500000)⟩, ⟨568, true, (2516/15625)⟩, ⟨345, true, (31383/250000)⟩, ⟨45, true, (106579/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 17, 18, 19, 24, 32, 33, 48, 49, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 32, [3, 32, 10, 33, 9], ⟨346, true, (1299/12500)⟩⟩, ⟨.polynomial 21, [6, 29, 17, 36, 18], ⟨48, true, (33067/200000)⟩⟩, ⟨.polynomial 4, [5, 30, 37, 32, 19], ⟨148, true, (44489/200000)⟩⟩, ⟨.polynomial 5, [41, 33, 7, 18, 15], ⟨45, true, (108841/500000)⟩⟩, ⟨.polynomial 22, [38, 32, 4, 34, 24], ⟨345, true, (64029/500000)⟩⟩, ⟨.polynomial 23, [18, 35, 9, 8, 17], ⟨14, true, (14043/50000)⟩⟩, ⟨.polynomial 24, [19, 32, 10, 8, 18], ⟨17, true, (87699/500000)⟩⟩, ⟨.polynomial 25, [14, 20, 43, 10, 5, 40, 28], ⟨46, true, (139211/1000000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (139211/1000000)⟩, ⟨17, true, (87699/500000)⟩, ⟨14, true, (14043/50000)⟩, ⟨345, true, (64029/500000)⟩, ⟨45, true, (108841/500000)⟩, ⟨148, true, (44489/200000)⟩, ⟨48, true, (33067/200000)⟩, ⟨346, true, (1299/12500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [36, 10, 8, 35, 43, 34, 25], ⟨178, true, (36679/200000)⟩⟩, ⟨.polynomial 10, [43, 45, 13, 40, 22, 23, 34], ⟨168, true, (10637/62500)⟩⟩, ⟨.polynomial 28, [5, 0, 40, 41, 44, 17, 28], ⟨568, true, (22349/125000)⟩⟩, ⟨.polynomial 29, [12, 3, 10], ⟨34, true, (353009/1000000)⟩⟩, ⟨.polynomial 11, [49, 5, 38], ⟨15, true, (180699/500000)⟩⟩, ⟨.polynomial 33, [12, 46, 24], ⟨134, true, (28477/62500)⟩⟩, ⟨.polynomial 12, [47, 45, 4], ⟨138, true, (11131/31250)⟩⟩, ⟨.polynomial 14, [2], ⟨13, true, (180699/500000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (180699/500000)⟩, ⟨138, true, (11131/31250)⟩, ⟨134, true, (28477/62500)⟩, ⟨15, true, (180699/500000)⟩, ⟨34, true, (353009/1000000)⟩, ⟨568, true, (22349/125000)⟩, ⟨168, true, (10637/62500)⟩, ⟨178, true, (36679/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [2], ⟨145, false, (34023/62500)⟩⟩, ⟨.polynomial 16, [12], ⟨135, false, (435971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [42, 49, 54, 19, 12, 4, 15], ⟨146, true, (270649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 50, 55, 20, 12, 21, 10], ⟨167, true, (8311/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 46, 13, 57, 8, 15, 6], ⟨347, true, (41183/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [44, 47, 14, 58, 5, 3], ⟨137, false, (143821/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 48, 15, 59, 14, 30, 3], ⟨467, true, (19121/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 49, 16, 60, 21, 51, 20], ⟨478, true, (121433/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (121433/1000000)⟩, ⟨467, true, (19121/125000)⟩, ⟨137, false, (143821/250000)⟩, ⟨347, true, (41183/200000)⟩, ⟨167, true, (8311/40000)⟩, ⟨146, true, (270649/1000000)⟩, ⟨135, false, (435971/500000)⟩, ⟨145, false, (34023/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [6, 50, 26, 43, 8, 11], ⟨17, true, (188507/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [3, 5, 57, 58, 9, 31], ⟨36, true, (23241/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 6, 58, 59, 12, 5], ⟨346, true, (21389/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [5, 7, 59, 60, 22, 57, 56], ⟨456, true, (13573/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 8, 60, 61, 63, 25, 4], ⟨468, true, (59261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 55, 56, 58, 17, 67, 13], ⟨37, true, (384623/1000000)⟩⟩, ⟨.polynomial 17, [4, 22, 3], ⟨34, true, (362361/1000000)⟩⟩, ⟨.polynomial 18, [68, 6, 57], ⟨15, true, (374507/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (374507/1000000)⟩, ⟨34, true, (362361/1000000)⟩, ⟨37, true, (384623/1000000)⟩, ⟨468, true, (59261/500000)⟩, ⟨456, true, (13573/100000)⟩, ⟨346, true, (21389/200000)⟩, ⟨36, true, (23241/200000)⟩, ⟨17, true, (188507/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [5, 65, 13], ⟨134, true, (235297/500000)⟩⟩, ⟨.polynomial 19, [66, 65, 13], ⟨137, true, (15751/40000)⟩⟩, ⟨.polynomial 31, [18, 66, 4, 67, 12], ⟨36, true, (120601/1000000)⟩⟩, ⟨.polynomial 2, [30, 20, 70, 69, 53], ⟨358, true, (152781/1000000)⟩⟩, ⟨.polynomial 32, [3, 68, 15, 69, 14], ⟨346, true, (109363/1000000)⟩⟩, ⟨.polynomial 21, [6, 65, 33, 72, 54], ⟨48, true, (176287/1000000)⟩⟩, ⟨.polynomial 4, [5, 66, 73, 68, 55], ⟨148, true, (227817/1000000)⟩⟩, ⟨.polynomial 5, [77, 69, 7, 34, 21], ⟨45, true, (224483/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (224483/1000000)⟩, ⟨148, true, (227817/1000000)⟩, ⟨48, true, (176287/1000000)⟩, ⟨346, true, (109363/1000000)⟩, ⟨358, true, (152781/1000000)⟩, ⟨36, true, (120601/1000000)⟩, ⟨137, true, (15751/40000)⟩, ⟨134, true, (235297/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨45, true, (224483/1000000)⟩, ⟨148, true, (227817/1000000)⟩, ⟨48, true, (176287/1000000)⟩, ⟨346, true, (109363/1000000)⟩, ⟨358, true, (152781/1000000)⟩, ⟨36, true, (120601/1000000)⟩, ⟨137, true, (15751/40000)⟩, ⟨134, true, (235297/500000)⟩, ⟨15, true, (374507/1000000)⟩, ⟨37, true, (384623/1000000)⟩, ⟨468, true, (59261/500000)⟩, ⟨456, true, (13573/100000)⟩, ⟨467, true, (19121/125000)⟩, ⟨146, true, (270649/1000000)⟩, ⟨135, false, (435971/500000)⟩, ⟨13, true, (180699/500000)⟩, ⟨138, true, (11131/31250)⟩, ⟨568, true, (22349/125000)⟩, ⟨46, true, (139211/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 17, 21, 22, 24, 25, 29, 32, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [36, 30, 4, 32, 22], ⟨345, true, (6473/50000)⟩⟩, ⟨.polynomial 23, [16, 33, 9, 8, 15], ⟨14, true, (158881/500000)⟩⟩, ⟨.polynomial 24, [17, 30, 10, 8, 16], ⟨17, true, (51919/250000)⟩⟩, ⟨.polynomial 34, [2, 0, 35, 12, 10, 42, 17], ⟨47, true, (204097/1000000)⟩⟩, ⟨.polynomial 35, [22, 10, 16, 19, 0, 39, 24], ⟨67, true, (17903/100000)⟩⟩, ⟨.polynomial 25, [15, 20, 43, 12, 7, 40, 28], ⟨46, true, (74633/500000)⟩⟩, ⟨.polynomial 27, [7, 27, 22, 37, 43, 34, 26], ⟨578, true, (112423/1000000)⟩⟩, ⟨.polynomial 8, [37, 13, 11, 36, 44, 35, 26], ⟨178, true, (97187/500000)⟩⟩]
def state14 : List Endpoint := [⟨178, true, (97187/500000)⟩, ⟨578, true, (112423/1000000)⟩, ⟨46, true, (74633/500000)⟩, ⟨67, true, (17903/100000)⟩, ⟨47, true, (204097/1000000)⟩, ⟨17, true, (51919/250000)⟩, ⟨14, true, (158881/500000)⟩, ⟨345, true, (6473/50000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [44, 46, 16, 41, 23, 25, 35], ⟨168, true, (187093/1000000)⟩⟩, ⟨.polynomial 28, [8, 0, 41, 42, 45, 19, 29], ⟨568, true, (11479/62500)⟩⟩, ⟨.polynomial 29, [15, 4, 13], ⟨34, true, (37923/100000)⟩⟩, ⟨.polynomial 36, [16, 6, 45], ⟨37, true, (392631/1000000)⟩⟩, ⟨.polynomial 37, [17, 50, 45], ⟨38, true, (306601/1000000)⟩⟩, ⟨.polynomial 11, [52, 10, 41], ⟨15, true, (98419/250000)⟩⟩, ⟨.polynomial 33, [17, 49, 27], ⟨134, true, (118253/250000)⟩⟩, ⟨.polynomial 12, [50, 48, 6], ⟨138, true, (373093/1000000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (373093/1000000)⟩, ⟨134, true, (118253/250000)⟩, ⟨15, true, (98419/250000)⟩, ⟨38, true, (306601/1000000)⟩, ⟨37, true, (392631/1000000)⟩, ⟨34, true, (37923/100000)⟩, ⟨568, true, (11479/62500)⟩, ⟨168, true, (187093/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [44, 9, 8], ⟨158, true, (399797/1000000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (98419/250000)⟩⟩, ⟨.polynomial 15, [3], ⟨145, false, (131747/250000)⟩⟩, ⟨.polynomial 16, [18], ⟨135, false, (43527/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [46, 53, 58, 25, 18, 5, 21], ⟨146, true, (141609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [47, 54, 59, 26, 7, 57, 4], ⟨156, true, (222317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 55, 60, 27, 19, 28, 14], ⟨167, true, (45907/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 51, 20, 62, 12, 22, 8], ⟨347, true, (42613/200000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (42613/200000)⟩, ⟨167, true, (45907/200000)⟩, ⟨156, true, (222317/500000)⟩, ⟨146, true, (141609/500000)⟩, ⟨135, false, (43527/50000)⟩, ⟨145, false, (131747/250000)⟩, ⟨13, true, (98419/250000)⟩, ⟨158, true, (399797/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 52, 21, 63, 6, 4], ⟨137, false, (569729/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [50, 53, 22, 64, 12, 29, 9], ⟨378, true, (411/2000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 54, 23, 65, 20, 37, 5], ⟨467, true, (7921/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [52, 55, 24, 66, 29, 57, 28], ⟨478, true, (123733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [8, 56, 34, 49, 10, 14], ⟨17, true, (220129/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 6, 63, 64, 11, 17], ⟨36, true, (128353/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 7, 64, 65, 15, 6], ⟨346, true, (13999/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [6, 8, 65, 66, 15, 5], ⟨368, true, (47223/500000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (47223/500000)⟩, ⟨346, true, (13999/125000)⟩, ⟨36, true, (128353/1000000)⟩, ⟨17, true, (220129/1000000)⟩, ⟨478, true, (123733/1000000)⟩, ⟨467, true, (7921/50000)⟩, ⟨378, true, (411/2000)⟩, ⟨137, false, (569729/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [7, 9, 66, 67, 31, 64, 63], ⟨456, true, (2761/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 10, 67, 68, 53, 62], ⟨146, false, (235217/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 11, 68, 69, 71, 35, 6], ⟨468, true, (120023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 63, 64, 66, 24, 75, 17], ⟨37, true, (51041/125000)⟩⟩, ⟨.polynomial 17, [6, 30, 5], ⟨34, true, (389611/1000000)⟩⟩, ⟨.polynomial 18, [76, 8, 65], ⟨15, true, (406129/1000000)⟩⟩, ⟨.polynomial 30, [7, 73, 17], ⟨134, true, (48821/100000)⟩⟩, ⟨.polynomial 19, [74, 73, 16], ⟨137, true, (83107/200000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (83107/200000)⟩, ⟨134, true, (48821/100000)⟩, ⟨15, true, (406129/1000000)⟩, ⟨34, true, (389611/1000000)⟩, ⟨37, true, (51041/125000)⟩, ⟨468, true, (120023/1000000)⟩, ⟨146, false, (235217/500000)⟩, ⟨456, true, (2761/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨137, true, (83107/200000)⟩, ⟨134, true, (48821/100000)⟩, ⟨15, true, (406129/1000000)⟩, ⟨34, true, (389611/1000000)⟩, ⟨37, true, (51041/125000)⟩, ⟨468, true, (120023/1000000)⟩, ⟨146, false, (235217/500000)⟩, ⟨456, true, (2761/20000)⟩, ⟨368, true, (47223/500000)⟩, ⟨467, true, (7921/50000)⟩, ⟨378, true, (411/2000)⟩, ⟨137, false, (569729/1000000)⟩, ⟨347, true, (42613/200000)⟩, ⟨156, true, (222317/500000)⟩, ⟨146, true, (141609/500000)⟩, ⟨135, false, (43527/50000)⟩, ⟨13, true, (98419/250000)⟩, ⟨568, true, (11479/62500)⟩, ⟨168, true, (187093/1000000)⟩, ⟨46, true, (74633/500000)⟩, ⟨345, true, (6473/50000)⟩, ⟨45, true, (224483/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 18, 19, 20, 22, 30, 31, 34, 39, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [37, 8, 18], ⟨138, true, (374539/1000000)⟩⟩, ⟨.polynomial 31, [17, 37, 5, 38, 12], ⟨36, true, (26183/200000)⟩⟩, ⟨.polynomial 2, [22, 1, 41, 40, 25], ⟨358, true, (4899/31250)⟩⟩, ⟨.polynomial 32, [4, 39, 15, 40, 14], ⟨346, true, (14309/125000)⟩⟩, ⟨.polynomial 39, [41, 14, 3, 40, 15], ⟨368, true, (47341/500000)⟩⟩, ⟨.polynomial 21, [8, 38, 26, 44, 27], ⟨48, true, (46659/250000)⟩⟩, ⟨.polynomial 4, [7, 39, 45, 41, 28], ⟨148, true, (233171/1000000)⟩⟩, ⟨.polynomial 5, [49, 42, 9, 27, 22], ⟨45, true, (230151/1000000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (230151/1000000)⟩, ⟨148, true, (233171/1000000)⟩, ⟨48, true, (46659/250000)⟩, ⟨368, true, (47341/500000)⟩, ⟨346, true, (14309/125000)⟩, ⟨358, true, (4899/31250)⟩, ⟨36, true, (26183/200000)⟩, ⟨138, true, (374539/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [46, 41, 5, 43, 33], ⟨345, true, (32701/250000)⟩⟩, ⟨.polynomial 23, [25, 44, 11, 10, 24], ⟨14, true, (353931/1000000)⟩⟩, ⟨.polynomial 24, [26, 41, 12, 10, 25], ⟨17, true, (117957/500000)⟩⟩, ⟨.polynomial 34, [2, 0, 46, 15, 12, 52, 26], ⟨47, true, (54617/250000)⟩⟩, ⟨.polynomial 40, [4, 49, 19, 28, 31, 50, 35], ⟨56, true, (12437/50000)⟩⟩, ⟨.polynomial 35, [32, 13, 22, 29, 1, 50, 36], ⟨67, true, (40141/200000)⟩⟩, ⟨.polynomial 25, [19, 30, 54, 15, 8, 51, 40], ⟨46, true, (39859/250000)⟩⟩, ⟨.polynomial 27, [8, 39, 14, 49, 54, 46, 38], ⟨578, true, (11607/100000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (11607/100000)⟩, ⟨46, true, (39859/250000)⟩, ⟨67, true, (40141/200000)⟩, ⟨56, true, (12437/50000)⟩, ⟨47, true, (54617/250000)⟩, ⟨17, true, (117957/500000)⟩, ⟨14, true, (353931/1000000)⟩, ⟨345, true, (32701/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [7, 34, 49, 53, 55, 29, 22], ⟨358, true, (31661/200000)⟩⟩, ⟨.polynomial 8, [50, 17, 0, 49, 56, 48, 39], ⟨178, true, (202667/1000000)⟩⟩, ⟨.polynomial 10, [56, 58, 20, 13, 34, 35, 48], ⟨168, true, (1/5)⟩⟩, ⟨.polynomial 28, [10, 0, 54, 14, 57, 24, 42], ⟨568, true, (3769/20000)⟩⟩, ⟨.polynomial 29, [18, 5, 16], ⟨34, true, (404823/1000000)⟩⟩, ⟨.polynomial 36, [19, 7, 57], ⟨37, true, (21231/50000)⟩⟩, ⟨.polynomial 37, [20, 62, 17], ⟨38, true, (318597/1000000)⟩⟩, ⟨.polynomial 11, [64, 12, 54], ⟨15, true, (210957/500000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (210957/500000)⟩, ⟨38, true, (318597/1000000)⟩, ⟨37, true, (21231/50000)⟩, ⟨34, true, (404823/1000000)⟩, ⟨568, true, (3769/20000)⟩, ⟨168, true, (1/5)⟩, ⟨178, true, (202667/1000000)⟩, ⟨358, true, (31661/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [20, 61, 38], ⟨134, true, (49069/100000)⟩⟩, ⟨.polynomial 12, [62, 20, 6], ⟨138, true, (193841/500000)⟩⟩, ⟨.polynomial 13, [57, 10, 8], ⟨158, true, (411737/1000000)⟩⟩, ⟨.polynomial 14, [3], ⟨13, true, (210957/500000)⟩⟩, ⟨.polynomial 16, [19], ⟨135, false, (217299/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [58, 24, 69, 27, 19, 4, 22], ⟨146, true, (59213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 25, 70, 28, 6, 68, 3], ⟨156, true, (46011/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [60, 26, 71, 29, 72, 55, 15], ⟨567, true, (55749/500000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (55749/500000)⟩, ⟨156, true, (46011/100000)⟩, ⟨146, true, (59213/200000)⟩, ⟨135, false, (217299/250000)⟩, ⟨13, true, (210957/500000)⟩, ⟨158, true, (411737/1000000)⟩, ⟨138, true, (193841/500000)⟩, ⟨134, true, (49069/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 27, 72, 30, 21, 32, 14], ⟨167, true, (243451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 64, 22, 74, 12, 24, 8], ⟨347, true, (6879/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [62, 65, 23, 75, 6, 5], ⟨137, false, (112957/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [63, 66, 24, 76, 12, 18, 9], ⟨378, true, (213213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 67, 25, 77, 21, 43, 6], ⟨467, true, (163329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 68, 26, 78, 31, 70, 30], ⟨478, true, (62973/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [9, 69, 38, 62, 10, 14], ⟨17, true, (123423/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 6, 75, 76, 11, 17], ⟨36, true, (69697/500000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (69697/500000)⟩, ⟨17, true, (123423/500000)⟩, ⟨478, true, (62973/500000)⟩, ⟨467, true, (163329/1000000)⟩, ⟨378, true, (213213/1000000)⟩, ⟨137, false, (112957/200000)⟩, ⟨347, true, (6879/31250)⟩, ⟨167, true, (243451/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨36, true, (69697/500000)⟩, ⟨17, true, (123423/500000)⟩, ⟨478, true, (62973/500000)⟩, ⟨467, true, (163329/1000000)⟩, ⟨378, true, (213213/1000000)⟩, ⟨137, false, (112957/200000)⟩, ⟨347, true, (6879/31250)⟩, ⟨167, true, (243451/1000000)⟩, ⟨567, true, (55749/500000)⟩, ⟨156, true, (46011/100000)⟩, ⟨146, true, (59213/200000)⟩, ⟨135, false, (217299/250000)⟩, ⟨13, true, (210957/500000)⟩, ⟨138, true, (193841/500000)⟩, ⟨134, true, (49069/100000)⟩, ⟨568, true, (3769/20000)⟩, ⟨168, true, (1/5)⟩, ⟨46, true, (39859/250000)⟩, ⟨67, true, (40141/200000)⟩, ⟨56, true, (12437/50000)⟩, ⟨345, true, (32701/250000)⟩, ⟨45, true, (230151/1000000)⟩, ⟨148, true, (233171/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 25, 26, 27, 31, 32, 33, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 7, 37, 38, 14, 6], ⟨346, true, (58523/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 8, 38, 39, 40, 26], ⟨356, true, (14267/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [7, 9, 39, 40, 15, 6], ⟨368, true, (49473/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 10, 40, 41, 23, 39, 38], ⟨456, true, (139923/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 11, 41, 42, 28, 37], ⟨146, false, (468241/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 12, 42, 43, 45, 27, 7], ⟨468, true, (60753/500000)⟩⟩, ⟨.polynomial 17, [6, 23, 5], ⟨34, true, (103969/250000)⟩⟩, ⟨.polynomial 42, [7, 26, 5], ⟨35, true, (132701/250000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (132701/250000)⟩, ⟨34, true, (103969/250000)⟩, ⟨468, true, (60753/500000)⟩, ⟨146, false, (468241/1000000)⟩, ⟨456, true, (139923/1000000)⟩, ⟨368, true, (49473/500000)⟩, ⟨356, true, (14267/100000)⟩, ⟨346, true, (58523/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [8, 26, 45], ⟨37, true, (433099/1000000)⟩⟩, ⟨.polynomial 18, [51, 10, 41], ⟨15, true, (216423/500000)⟩⟩, ⟨.polynomial 30, [9, 48, 20], ⟨134, true, (506111/1000000)⟩⟩, ⟨.polynomial 44, [9, 49, 20], ⟨135, true, (34789/50000)⟩⟩, ⟨.polynomial 19, [50, 49, 19], ⟨137, true, (429451/1000000)⟩⟩, ⟨.polynomial 38, [51, 10, 29], ⟨138, true, (195973/500000)⟩⟩, ⟨.polynomial 31, [26, 51, 5, 52, 19], ⟨36, true, (14079/100000)⟩⟩, ⟨.polynomial 2, [35, 1, 55, 3, 39], ⟨358, true, (160853/1000000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (160853/1000000)⟩, ⟨36, true, (14079/100000)⟩, ⟨138, true, (195973/500000)⟩, ⟨137, true, (429451/1000000)⟩, ⟨135, true, (34789/50000)⟩, ⟨134, true, (506111/1000000)⟩, ⟨15, true, (216423/500000)⟩, ⟨37, true, (433099/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [5, 53, 22, 54, 21], ⟨346, true, (23917/200000)⟩⟩, ⟨.polynomial 3, [5, 54, 42, 55, 22], ⟨356, true, (142963/1000000)⟩⟩, ⟨.polynomial 39, [56, 22, 4, 55, 23], ⟨368, true, (1557/15625)⟩⟩, ⟨.polynomial 21, [12, 53, 40, 59, 42], ⟨48, true, (196341/1000000)⟩⟩, ⟨.polynomial 4, [9, 54, 60, 56, 43], ⟨148, true, (59653/250000)⟩⟩, ⟨.polynomial 5, [13, 57, 11, 41, 32], ⟨45, true, (235519/1000000)⟩⟩, ⟨.polynomial 6, [14, 54, 64, 10, 51], ⟨357, true, (172839/1000000)⟩⟩, ⟨.polynomial 22, [11, 57, 7, 59, 49], ⟨345, true, (132381/1000000)⟩⟩]
def state26 : List Endpoint := [⟨345, true, (132381/1000000)⟩, ⟨357, true, (172839/1000000)⟩, ⟨45, true, (235519/1000000)⟩, ⟨148, true, (59653/250000)⟩, ⟨48, true, (196341/1000000)⟩, ⟨368, true, (1557/15625)⟩, ⟨356, true, (142963/1000000)⟩, ⟨346, true, (23917/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [36, 60, 14, 13, 35], ⟨14, true, (387463/1000000)⟩⟩, ⟨.polynomial 24, [37, 57, 15, 12, 36], ⟨17, true, (129501/500000)⟩⟩, ⟨.polynomial 34, [2, 0, 62, 17, 15, 68, 37], ⟨47, true, (232617/1000000)⟩⟩, ⟨.polynomial 40, [5, 65, 23, 39, 44, 15, 51], ⟨56, true, (133059/500000)⟩⟩, ⟨.polynomial 35, [45, 15, 31, 40, 1, 66, 52], ⟨67, true, (110273/500000)⟩⟩, ⟨.polynomial 25, [23, 41, 70, 18, 9, 67, 56], ⟨46, true, (6759/40000)⟩⟩, ⟨.polynomial 45, [46, 65, 24, 62, 9, 38, 25], ⟨578, true, (60337/500000)⟩⟩, ⟨.polynomial 41, [7, 47, 65, 69, 71, 40, 26], ⟨358, true, (104/625)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (104/625)⟩, ⟨578, true, (60337/500000)⟩, ⟨46, true, (6759/40000)⟩, ⟨67, true, (110273/500000)⟩, ⟨56, true, (133059/500000)⟩, ⟨47, true, (232617/1000000)⟩, ⟨17, true, (129501/500000)⟩, ⟨14, true, (387463/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨358, true, (104/625)⟩, ⟨578, true, (60337/500000)⟩, ⟨46, true, (6759/40000)⟩, ⟨67, true, (110273/500000)⟩, ⟨56, true, (133059/500000)⟩, ⟨17, true, (129501/500000)⟩, ⟨14, true, (387463/1000000)⟩, ⟨345, true, (132381/1000000)⟩, ⟨357, true, (172839/1000000)⟩, ⟨148, true, (59653/250000)⟩, ⟨48, true, (196341/1000000)⟩, ⟨368, true, (1557/15625)⟩, ⟨356, true, (142963/1000000)⟩, ⟨346, true, (23917/200000)⟩, ⟨36, true, (14079/100000)⟩, ⟨137, true, (429451/1000000)⟩, ⟨135, true, (34789/50000)⟩, ⟨15, true, (216423/500000)⟩, ⟨468, true, (60753/500000)⟩, ⟨456, true, (139923/1000000)⟩, ⟨156, true, (46011/100000)⟩, ⟨146, true, (59213/200000)⟩, ⟨13, true, (210957/500000)⟩, ⟨568, true, (3769/20000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 26, 28, 41, 42, 44, 47, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [34, 15, 0, 33, 39, 32, 24], ⟨178, true, (52339/250000)⟩⟩, ⟨.polynomial 10, [17, 41, 18, 12, 23, 24, 32], ⟨168, true, (53437/250000)⟩⟩, ⟨.polynomial 28, [9, 0, 38, 13, 18, 20, 27], ⟨568, true, (195061/1000000)⟩⟩, ⟨.polynomial 29, [17, 5, 16], ⟨34, true, (8587/20000)⟩⟩, ⟨.polynomial 46, [18, 8, 16], ⟨35, true, (549871/1000000)⟩⟩, ⟨.polynomial 36, [19, 8, 42], ⟨37, true, (7099/15625)⟩⟩, ⟨.polynomial 37, [20, 46, 17], ⟨38, true, (166719/500000)⟩⟩, ⟨.polynomial 11, [48, 12, 39], ⟨15, true, (222501/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (222501/500000)⟩, ⟨38, true, (166719/500000)⟩, ⟨37, true, (7099/15625)⟩, ⟨35, true, (549871/1000000)⟩, ⟨34, true, (8587/20000)⟩, ⟨568, true, (195061/1000000)⟩, ⟨168, true, (53437/250000)⟩, ⟨178, true, (52339/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 33, [21, 46, 29], ⟨134, true, (10173/20000)⟩⟩, ⟨.polynomial 47, [21, 47, 29], ⟨135, true, (696073/1000000)⟩⟩, ⟨.polynomial 12, [48, 21, 8], ⟨138, true, (101599/250000)⟩⟩, ⟨.polynomial 13, [43, 12, 10], ⟨158, true, (42303/100000)⟩⟩, ⟨.polynomial 14, [4], ⟨13, true, (222501/500000)⟩⟩, ⟨.polynomial 16, [20], ⟨135, false, (867619/1000000)⟩⟩, ⟨.polynomial 16, [4], ⟨345, false, (303927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [45, 26, 55, 29, 21, 6, 24], ⟨146, true, (309617/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (309617/1000000)⟩, ⟨345, false, (303927/1000000)⟩, ⟨135, false, (867619/1000000)⟩, ⟨13, true, (222501/500000)⟩, ⟨158, true, (42303/100000)⟩, ⟨138, true, (101599/250000)⟩, ⟨135, true, (696073/1000000)⟩, ⟨134, true, (10173/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [46, 27, 56, 30, 8, 6, 4], ⟨156, true, (236029/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [47, 28, 57, 31, 58, 25, 18], ⟨567, true, (113123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 29, 58, 32, 23, 33, 17], ⟨167, true, (254533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 51, 24, 60, 15, 26, 10], ⟨347, true, (227247/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [49, 52, 25, 61, 15, 10], ⟨357, true, (175567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [50, 53, 26, 62, 8, 7], ⟨137, false, (560399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [51, 54, 27, 63, 15, 22, 11], ⟨378, true, (44751/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 55, 28, 64, 25, 42, 7], ⟨467, true, (20991/125000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (20991/125000)⟩, ⟨378, true, (44751/200000)⟩, ⟨137, false, (560399/1000000)⟩, ⟨357, true, (175567/1000000)⟩, ⟨347, true, (227247/1000000)⟩, ⟨167, true, (254533/1000000)⟩, ⟨567, true, (113123/1000000)⟩, ⟨156, true, (236029/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 56, 29, 65, 34, 58, 33], ⟨478, true, (1601/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 57, 40, 4, 12, 17], ⟨17, true, (53593/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 7, 63, 64, 13, 20], ⟨36, true, (2332/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 8, 64, 65, 18, 7], ⟨346, true, (30531/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 9, 65, 66, 18, 7], ⟨356, true, (144651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [7, 10, 66, 67, 18, 6], ⟨368, true, (4183/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 11, 67, 68, 37, 66, 65], ⟨456, true, (70877/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 12, 68, 69, 56, 64], ⟨146, false, (233131/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, false, (233131/500000)⟩, ⟨456, true, (70877/500000)⟩, ⟨368, true, (4183/40000)⟩, ⟨356, true, (144651/1000000)⟩, ⟨346, true, (30531/250000)⟩, ⟨36, true, (2332/15625)⟩, ⟨17, true, (53593/200000)⟩, ⟨478, true, (1601/12500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 13, 69, 70, 71, 41, 7], ⟨468, true, (61493/500000)⟩⟩, ⟨.polynomial 17, [6, 35, 5], ⟨34, true, (440347/1000000)⟩⟩, ⟨.polynomial 42, [7, 38, 5], ⟨35, true, (560017/1000000)⟩⟩, ⟨.polynomial 43, [8, 38, 72], ⟨37, true, (231397/500000)⟩⟩, ⟨.polynomial 18, [77, 10, 68], ⟨15, true, (90793/200000)⟩⟩, ⟨.polynomial 30, [9, 75, 21], ⟨134, true, (524741/1000000)⟩⟩, ⟨.polynomial 44, [9, 76, 21], ⟨135, true, (709709/1000000)⟩⟩, ⟨.polynomial 19, [77, 76, 20], ⟨137, true, (440533/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (440533/1000000)⟩, ⟨135, true, (709709/1000000)⟩, ⟨134, true, (524741/1000000)⟩, ⟨15, true, (90793/200000)⟩, ⟨37, true, (231397/500000)⟩, ⟨35, true, (560017/1000000)⟩, ⟨34, true, (440347/1000000)⟩, ⟨468, true, (61493/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨137, true, (440533/1000000)⟩, ⟨135, true, (709709/1000000)⟩, ⟨134, true, (524741/1000000)⟩, ⟨15, true, (90793/200000)⟩, ⟨37, true, (231397/500000)⟩, ⟨35, true, (560017/1000000)⟩, ⟨34, true, (440347/1000000)⟩, ⟨468, true, (61493/500000)⟩, ⟨146, false, (233131/500000)⟩, ⟨456, true, (70877/500000)⟩, ⟨368, true, (4183/40000)⟩, ⟨467, true, (20991/125000)⟩, ⟨378, true, (44751/200000)⟩, ⟨137, false, (560399/1000000)⟩, ⟨357, true, (175567/1000000)⟩, ⟨347, true, (227247/1000000)⟩, ⟨567, true, (113123/1000000)⟩, ⟨156, true, (236029/500000)⟩, ⟨146, true, (309617/1000000)⟩, ⟨345, false, (303927/1000000)⟩, ⟨135, false, (867619/1000000)⟩, ⟨13, true, (222501/500000)⟩, ⟨568, true, (195061/1000000)⟩, ⟨168, true, (53437/250000)⟩, ⟨46, true, (6759/40000)⟩, ⟨14, true, (387463/1000000)⟩, ⟨345, true, (132381/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 37, 38, 42, 46, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [40, 10, 23], ⟨138, true, (411323/1000000)⟩⟩, ⟨.polynomial 31, [22, 40, 5, 41, 14], ⟨36, true, (150651/1000000)⟩⟩, ⟨.polynomial 2, [28, 1, 43, 3, 29], ⟨358, true, (33413/200000)⟩⟩, ⟨.polynomial 32, [5, 42, 18, 43, 16], ⟨346, true, (62397/500000)⟩⟩, ⟨.polynomial 3, [5, 43, 18, 44, 17], ⟨356, true, (73457/500000)⟩⟩, ⟨.polynomial 39, [45, 17, 4, 44, 18], ⟨368, true, (105393/1000000)⟩⟩, ⟨.polynomial 48, [12, 44, 31, 32, 33], ⟨45, true, (120769/500000)⟩⟩, ⟨.polynomial 21, [13, 43, 0, 48, 26], ⟨48, true, (208653/1000000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (208653/1000000)⟩, ⟨45, true, (120769/500000)⟩, ⟨368, true, (105393/1000000)⟩, ⟨356, true, (73457/500000)⟩, ⟨346, true, (62397/500000)⟩, ⟨358, true, (33413/200000)⟩, ⟨36, true, (150651/1000000)⟩, ⟨138, true, (411323/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [10, 44, 49, 46, 27], ⟨148, true, (12297/50000)⟩⟩, ⟨.polynomial 5, [14, 47, 12, 35, 29], ⟨45, true, (4987/20000)⟩⟩, ⟨.polynomial 6, [15, 44, 53, 11, 41], ⟨357, true, (89459/500000)⟩⟩, ⟨.polynomial 22, [12, 47, 8, 49, 39], ⟨345, true, (136039/1000000)⟩⟩, ⟨.polynomial 23, [33, 50, 15, 14, 32], ⟨14, true, (417659/1000000)⟩⟩, ⟨.polynomial 24, [34, 47, 16, 13, 33], ⟨17, true, (1391/5000)⟩⟩, ⟨.polynomial 34, [2, 0, 52, 18, 16, 57, 34], ⟨47, true, (15543/62500)⟩⟩, ⟨.polynomial 40, [5, 55, 24, 36, 39, 16, 42], ⟨56, true, (142991/500000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (142991/500000)⟩, ⟨47, true, (15543/62500)⟩, ⟨17, true, (1391/5000)⟩, ⟨14, true, (417659/1000000)⟩, ⟨345, true, (136039/1000000)⟩, ⟨357, true, (89459/500000)⟩, ⟨45, true, (4987/20000)⟩, ⟨148, true, (12297/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 35, [40, 16, 27, 37, 1, 56, 43], ⟨67, true, (238967/1000000)⟩⟩, ⟨.polynomial 25, [24, 38, 59, 19, 9, 57, 46], ⟨46, true, (89083/500000)⟩⟩, ⟨.polynomial 45, [41, 55, 25, 52, 9, 34, 26], ⟨578, true, (126833/1000000)⟩⟩, ⟨.polynomial 41, [7, 42, 55, 59, 60, 36, 27], ⟨358, true, (175069/1000000)⟩⟩, ⟨.polynomial 8, [56, 20, 0, 55, 61, 54, 39], ⟨178, true, (54207/250000)⟩⟩, ⟨.polynomial 10, [22, 63, 24, 15, 42, 43, 54], ⟨168, true, (228923/1000000)⟩⟩, ⟨.polynomial 29, [20, 4, 18], ⟨34, true, (453611/1000000)⟩⟩, ⟨.polynomial 46, [21, 7, 18], ⟨35, true, (583547/1000000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (583547/1000000)⟩, ⟨34, true, (453611/1000000)⟩, ⟨168, true, (228923/1000000)⟩, ⟨178, true, (54207/250000)⟩, ⟨358, true, (175069/1000000)⟩, ⟨578, true, (126833/1000000)⟩, ⟨46, true, (89083/500000)⟩, ⟨67, true, (238967/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [22, 7, 63], ⟨37, true, (241309/500000)⟩⟩, ⟨.polynomial 37, [23, 67, 19], ⟨38, true, (87261/250000)⟩⟩, ⟨.polynomial 11, [69, 12, 60], ⟨15, true, (2321/5000)⟩⟩, ⟨.polynomial 33, [23, 67, 45], ⟨134, true, (527411/1000000)⟩⟩, ⟨.polynomial 49, [17, 28, 62], ⟨135, true, (712451/1000000)⟩⟩, ⟨.polynomial 12, [69, 23, 7], ⟨138, true, (106829/250000)⟩⟩, ⟨.polynomial 13, [64, 11, 9], ⟨158, true, (436661/1000000)⟩⟩, ⟨.polynomial 14, [4], ⟨13, true, (2321/5000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (2321/5000)⟩, ⟨158, true, (436661/1000000)⟩, ⟨138, true, (106829/250000)⟩, ⟨135, true, (712451/1000000)⟩, ⟨134, true, (527411/1000000)⟩, ⟨15, true, (2321/5000)⟩, ⟨38, true, (87261/250000)⟩, ⟨37, true, (241309/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨13, true, (2321/5000)⟩, ⟨158, true, (436661/1000000)⟩, ⟨138, true, (106829/250000)⟩, ⟨135, true, (712451/1000000)⟩, ⟨134, true, (527411/1000000)⟩, ⟨15, true, (2321/5000)⟩, ⟨38, true, (87261/250000)⟩, ⟨37, true, (241309/500000)⟩, ⟨35, true, (583547/1000000)⟩, ⟨34, true, (453611/1000000)⟩, ⟨168, true, (228923/1000000)⟩, ⟨178, true, (54207/250000)⟩, ⟨358, true, (175069/1000000)⟩, ⟨578, true, (126833/1000000)⟩, ⟨46, true, (89083/500000)⟩, ⟨67, true, (238967/1000000)⟩, ⟨56, true, (142991/500000)⟩, ⟨17, true, (1391/5000)⟩, ⟨14, true, (417659/1000000)⟩, ⟨345, true, (136039/1000000)⟩, ⟨357, true, (89459/500000)⟩, ⟨148, true, (12297/50000)⟩, ⟨48, true, (208653/1000000)⟩, ⟨368, true, (105393/1000000)⟩, ⟨36, true, (150651/1000000)⟩, ⟨137, true, (440533/1000000)⟩, ⟨456, true, (70877/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 30, 32, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [19], ⟨135, false, (863961/1000000)⟩⟩, ⟨.polynomial 16, [4], ⟨345, false, (287549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [34, 25, 44, 26, 20, 6, 23], ⟨146, true, (324639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [35, 26, 45, 27, 8, 6, 4], ⟨156, true, (48741/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [36, 27, 46, 28, 47, 24, 17], ⟨567, true, (58131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 28, 47, 29, 22, 30, 16], ⟨167, true, (53061/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [37, 40, 23, 49, 15, 25, 10], ⟨347, true, (235937/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [38, 41, 24, 50, 15, 10], ⟨357, true, (9131/50000)⟩⟩]
def state37 : List Endpoint := [⟨357, true, (9131/50000)⟩, ⟨347, true, (235937/1000000)⟩, ⟨167, true, (53061/200000)⟩, ⟨567, true, (58131/500000)⟩, ⟨156, true, (48741/100000)⟩, ⟨146, true, (324639/1000000)⟩, ⟨345, false, (287549/1000000)⟩, ⟨135, false, (863961/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [39, 42, 25, 51, 8, 7], ⟨137, false, (555067/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [40, 43, 26, 52, 15, 21, 11], ⟨378, true, (29391/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 44, 27, 53, 24, 36, 7], ⟨467, true, (34531/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [42, 45, 28, 54, 33, 47, 32], ⟨478, true, (130847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 46, 37, 4, 12, 17], ⟨17, true, (286663/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 7, 52, 53, 13, 20], ⟨36, true, (39659/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 8, 53, 54, 18, 7], ⟨346, true, (15987/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 9, 54, 55, 18, 7], ⟨356, true, (74983/500000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (74983/500000)⟩, ⟨346, true, (15987/125000)⟩, ⟨36, true, (39659/250000)⟩, ⟨17, true, (286663/1000000)⟩, ⟨478, true, (130847/1000000)⟩, ⟨467, true, (34531/200000)⟩, ⟨378, true, (29391/125000)⟩, ⟨137, false, (555067/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [7, 10, 55, 56, 18, 6], ⟨368, true, (11099/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [8, 11, 56, 57, 36, 55, 54], ⟨456, true, (28947/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 12, 57, 58, 45, 53], ⟨146, false, (92763/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 13, 58, 59, 60, 40, 7], ⟨468, true, (24993/200000)⟩⟩, ⟨.polynomial 17, [6, 34, 5], ⟨34, true, (232349/500000)⟩⟩, ⟨.polynomial 42, [7, 37, 5], ⟨35, true, (74323/125000)⟩⟩, ⟨.polynomial 43, [8, 37, 61], ⟨37, true, (490603/1000000)⟩⟩, ⟨.polynomial 18, [66, 10, 57], ⟨15, true, (472663/1000000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (472663/1000000)⟩, ⟨37, true, (490603/1000000)⟩, ⟨35, true, (74323/125000)⟩, ⟨34, true, (232349/500000)⟩, ⟨468, true, (24993/200000)⟩, ⟨146, false, (92763/200000)⟩, ⟨456, true, (28947/200000)⟩, ⟨368, true, (11099/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 30, [9, 64, 21], ⟨134, true, (109107/200000)⟩⟩, ⟨.polynomial 44, [9, 65, 21], ⟨135, true, (91297/125000)⟩⟩, ⟨.polynomial 19, [66, 65, 20], ⟨137, true, (90261/200000)⟩⟩, ⟨.polynomial 38, [67, 10, 37], ⟨138, true, (432913/1000000)⟩⟩, ⟨.polynomial 31, [28, 67, 5, 68, 19], ⟨36, true, (79987/500000)⟩⟩, ⟨.polynomial 2, [48, 1, 70, 3, 56], ⟨358, true, (175891/1000000)⟩⟩, ⟨.polynomial 32, [5, 69, 23, 70, 21], ⟨346, true, (130933/1000000)⟩⟩, ⟨.polynomial 3, [5, 70, 23, 71, 22], ⟨356, true, (15297/100000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (15297/100000)⟩, ⟨346, true, (130933/1000000)⟩, ⟨358, true, (175891/1000000)⟩, ⟨36, true, (79987/500000)⟩, ⟨138, true, (432913/1000000)⟩, ⟨137, true, (90261/200000)⟩, ⟨135, true, (91297/125000)⟩, ⟨134, true, (109107/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [72, 22, 4, 71, 23], ⟨368, true, (13991/125000)⟩⟩, ⟨.polynomial 48, [12, 71, 51, 52, 60], ⟨45, true, (2069/8000)⟩⟩, ⟨.polynomial 21, [13, 70, 0, 75, 32], ⟨48, true, (233939/1000000)⟩⟩, ⟨.polynomial 4, [10, 71, 76, 73, 33], ⟨148, true, (266673/1000000)⟩⟩, ⟨.polynomial 5, [14, 74, 12, 55, 35], ⟨45, true, (53287/200000)⟩⟩, ⟨.polynomial 6, [15, 71, 80, 11, 68], ⟨357, true, (186701/1000000)⟩⟩, ⟨.polynomial 22, [12, 74, 8, 76, 66], ⟨345, true, (17667/125000)⟩⟩, ⟨.polynomial 23, [39, 77, 15, 14, 38], ⟨14, true, (11209/25000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (11209/25000)⟩, ⟨345, true, (17667/125000)⟩, ⟨357, true, (186701/1000000)⟩, ⟨45, true, (53287/200000)⟩, ⟨148, true, (266673/1000000)⟩, ⟨48, true, (233939/1000000)⟩, ⟨45, true, (2069/8000)⟩, ⟨368, true, (13991/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨14, true, (11209/25000)⟩, ⟨345, true, (17667/125000)⟩, ⟨357, true, (186701/1000000)⟩, ⟨45, true, (53287/200000)⟩, ⟨148, true, (266673/1000000)⟩, ⟨48, true, (233939/1000000)⟩, ⟨368, true, (13991/125000)⟩, ⟨356, true, (15297/100000)⟩, ⟨346, true, (130933/1000000)⟩, ⟨36, true, (79987/500000)⟩, ⟨138, true, (432913/1000000)⟩, ⟨137, true, (90261/200000)⟩, ⟨135, true, (91297/125000)⟩, ⟨134, true, (109107/200000)⟩, ⟨15, true, (472663/1000000)⟩, ⟨37, true, (490603/1000000)⟩, ⟨468, true, (24993/200000)⟩, ⟨146, false, (92763/200000)⟩, ⟨456, true, (28947/200000)⟩, ⟨467, true, (34531/200000)⟩, ⟨567, true, (58131/500000)⟩, ⟨156, true, (48741/100000)⟩, ⟨146, true, (324639/1000000)⟩, ⟨345, false, (287549/1000000)⟩, ⟨135, false, (863961/1000000)⟩, ⟨13, true, (2321/5000)⟩, ⟨168, true, (228923/1000000)⟩, ⟨46, true, (89083/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 29, 35, 36, 37, 38, 39, 40, 50, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 24, [25, 35, 14, 11, 24], ⟨17, true, (296871/1000000)⟩⟩, ⟨.polynomial 34, [2, 0, 40, 16, 14, 45, 25], ⟨47, true, (265719/1000000)⟩⟩, ⟨.polynomial 40, [5, 43, 20, 27, 29, 14, 30], ⟨56, true, (154017/500000)⟩⟩, ⟨.polynomial 35, [30, 14, 22, 28, 1, 44, 31], ⟨67, true, (64239/250000)⟩⟩, ⟨.polynomial 25, [20, 29, 47, 17, 9, 45, 34], ⟨46, true, (18913/100000)⟩⟩, ⟨.polynomial 26, [9, 12, 15, 23, 47, 26, 33], ⟨568, true, (206351/1000000)⟩⟩, ⟨.polynomial 45, [32, 44, 22, 41, 10, 26, 23], ⟨578, true, (137803/1000000)⟩⟩, ⟨.polynomial 41, [8, 33, 44, 48, 49, 28, 24], ⟨358, true, (186137/1000000)⟩⟩]
def state42 : List Endpoint := [⟨358, true, (186137/1000000)⟩, ⟨578, true, (137803/1000000)⟩, ⟨568, true, (206351/1000000)⟩, ⟨46, true, (18913/100000)⟩, ⟨67, true, (64239/250000)⟩, ⟨56, true, (154017/500000)⟩, ⟨47, true, (265719/1000000)⟩, ⟨17, true, (296871/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [45, 19, 0, 44, 50, 43, 31], ⟨178, true, (236241/1000000)⟩⟩, ⟨.polynomial 10, [21, 52, 23, 15, 34, 3, 43], ⟨168, true, (12357/50000)⟩⟩, ⟨.polynomial 29, [19, 5, 18], ⟨34, true, (480037/1000000)⟩⟩, ⟨.polynomial 46, [20, 8, 18], ⟨35, true, (310489/500000)⟩⟩, ⟨.polynomial 36, [21, 8, 52], ⟨37, true, (50993/100000)⟩⟩, ⟨.polynomial 37, [22, 56, 19], ⟨38, true, (182451/500000)⟩⟩, ⟨.polynomial 11, [58, 13, 49], ⟨15, true, (482871/1000000)⟩⟩, ⟨.polynomial 33, [23, 56, 37], ⟨134, true, (137143/250000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (137143/250000)⟩, ⟨15, true, (482871/1000000)⟩, ⟨38, true, (182451/500000)⟩, ⟨37, true, (50993/100000)⟩, ⟨35, true, (310489/500000)⟩, ⟨34, true, (480037/1000000)⟩, ⟨168, true, (12357/50000)⟩, ⟨178, true, (236241/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [23, 57, 37], ⟨135, true, (36669/50000)⟩⟩, ⟨.polynomial 12, [58, 23, 7], ⟨138, true, (113017/250000)⟩⟩, ⟨.polynomial 13, [53, 11, 9], ⟨158, true, (116761/250000)⟩⟩, ⟨.polynomial 14, [4], ⟨13, true, (482871/1000000)⟩⟩, ⟨.polynomial 16, [21], ⟨135, false, (107333/125000)⟩⟩, ⟨.polynomial 16, [4], ⟨345, false, (13331/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 28, 65, 31, 22, 6, 26], ⟨146, true, (17471/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 29, 66, 32, 8, 6, 4], ⟨156, true, (25711/50000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (25711/50000)⟩, ⟨146, true, (17471/50000)⟩, ⟨345, false, (13331/50000)⟩, ⟨135, false, (107333/125000)⟩, ⟨13, true, (482871/1000000)⟩, ⟨158, true, (116761/250000)⟩, ⟨138, true, (113017/250000)⟩, ⟨135, true, (36669/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [57, 30, 67, 33, 68, 26, 17], ⟨567, true, (121229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 31, 68, 34, 24, 36, 16], ⟨167, true, (56771/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 61, 25, 70, 15, 27, 10], ⟨347, true, (123223/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [59, 62, 26, 71, 15, 10], ⟨357, true, (47711/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [60, 63, 27, 72, 8, 7], ⟨137, false, (68579/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [61, 64, 28, 73, 15, 21, 11], ⟨378, true, (248799/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 65, 29, 74, 25, 48, 7], ⟨467, true, (179833/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 66, 30, 75, 36, 68, 35], ⟨478, true, (34333/250000)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (34333/250000)⟩, ⟨467, true, (179833/1000000)⟩, ⟨378, true, (248799/1000000)⟩, ⟨137, false, (68579/125000)⟩, ⟨357, true, (47711/250000)⟩, ⟨347, true, (123223/500000)⟩, ⟨167, true, (56771/200000)⟩, ⟨567, true, (121229/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [11, 67, 43, 4, 12, 17], ⟨17, true, (30609/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [4, 7, 73, 74, 13, 20], ⟨36, true, (42073/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [5, 8, 74, 75, 68, 19, 78], ⟨56, false, (120431/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 9, 75, 76, 19, 8], ⟨346, true, (26953/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 10, 76, 77, 19, 8], ⟨356, true, (156667/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 11, 77, 78, 19, 7], ⟨368, true, (23761/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [9, 12, 78, 79, 39, 77, 76], ⟨456, true, (149537/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [10, 13, 79, 80, 67, 75], ⟨146, false, (460799/1000000)⟩⟩]
def state46 : List Endpoint := [⟨146, false, (460799/1000000)⟩, ⟨456, true, (149537/1000000)⟩, ⟨368, true, (23761/200000)⟩, ⟨356, true, (156667/1000000)⟩, ⟨346, true, (26953/200000)⟩, ⟨56, false, (120431/250000)⟩, ⟨36, true, (42073/250000)⟩, ⟨17, true, (30609/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨146, false, (460799/1000000)⟩, ⟨456, true, (149537/1000000)⟩, ⟨368, true, (23761/200000)⟩, ⟨356, true, (156667/1000000)⟩, ⟨346, true, (26953/200000)⟩, ⟨56, false, (120431/250000)⟩, ⟨36, true, (42073/250000)⟩, ⟨17, true, (30609/100000)⟩, ⟨478, true, (34333/250000)⟩, ⟨467, true, (179833/1000000)⟩, ⟨378, true, (248799/1000000)⟩, ⟨137, false, (68579/125000)⟩, ⟨347, true, (123223/500000)⟩, ⟨167, true, (56771/200000)⟩, ⟨567, true, (121229/1000000)⟩, ⟨156, true, (25711/50000)⟩, ⟨146, true, (17471/50000)⟩, ⟨345, false, (13331/50000)⟩, ⟨135, false, (107333/125000)⟩, ⟨13, true, (482871/1000000)⟩, ⟨158, true, (116761/250000)⟩, ⟨168, true, (12357/50000)⟩, ⟨358, true, (186137/1000000)⟩, ⟨578, true, (137803/1000000)⟩, ⟨46, true, (18913/100000)⟩, ⟨67, true, (64239/250000)⟩, ⟨56, true, (154017/500000)⟩, ⟨14, true, (11209/25000)⟩, ⟨345, true, (17667/125000)⟩, ⟨148, true, (266673/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (6519046461/7875125000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 30, 32, 33, 35, 36, 37, 40, 41, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 13, 42, 43, 44, 29, 8], ⟨468, true, (64977/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [12, 14, 43, 44, 23, 21, 24], ⟨568, true, (10931/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [13, 15, 44, 45, 13], ⟨167, false, (45329/125000)⟩⟩, ⟨.polynomial 17, [9, 27, 7], ⟨34, true, (492187/1000000)⟩⟩, ⟨.polynomial 42, [10, 30, 7], ⟨35, true, (632993/1000000)⟩⟩, ⟨.polynomial 43, [11, 30, 47], ⟨37, true, (64781/125000)⟩⟩, ⟨.polynomial 50, [12, 51, 8], ⟨38, true, (380097/1000000)⟩⟩, ⟨.polynomial 18, [53, 14, 44], ⟨15, true, (49209/100000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (49209/100000)⟩, ⟨38, true, (380097/1000000)⟩, ⟨37, true, (64781/125000)⟩, ⟨35, true, (632993/1000000)⟩, ⟨34, true, (492187/1000000)⟩, ⟨167, false, (45329/125000)⟩, ⟨568, true, (10931/50000)⟩, ⟨468, true, (64977/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [12, 51, 24], ⟨134, true, (115437/200000)⟩⟩, ⟨.polynomial 44, [12, 52, 24], ⟨135, true, (763887/1000000)⟩⟩, ⟨.polynomial 19, [53, 52, 23], ⟨137, true, (93971/200000)⟩⟩, ⟨.polynomial 38, [54, 13, 32], ⟨138, true, (91789/200000)⟩⟩, ⟨.polynomial 31, [31, 54, 6, 55, 23], ⟨36, true, (84851/500000)⟩⟩, ⟨.polynomial 2, [41, 1, 57, 3, 43], ⟨358, true, (188497/1000000)⟩⟩, ⟨.polynomial 32, [5, 56, 26, 57, 25], ⟨346, true, (27923/200000)⟩⟩, ⟨.polynomial 39, [58, 25, 3, 57, 26], ⟨368, true, (119971/1000000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (119971/1000000)⟩, ⟨346, true, (27923/200000)⟩, ⟨358, true, (188497/1000000)⟩, ⟨36, true, (84851/500000)⟩, ⟨138, true, (91789/200000)⟩, ⟨137, true, (93971/200000)⟩, ⟨135, true, (763887/1000000)⟩, ⟨134, true, (115437/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [12, 57, 43, 44, 46], ⟨45, true, (69587/250000)⟩⟩, ⟨.polynomial 21, [13, 56, 0, 61, 34], ⟨48, true, (268771/1000000)⟩⟩, ⟨.polynomial 4, [9, 57, 62, 59, 35], ⟨148, true, (149323/500000)⟩⟩, ⟨.polynomial 5, [14, 60, 11, 47, 37], ⟨45, true, (17917/62500)⟩⟩, ⟨.polynomial 6, [15, 57, 66, 10, 54], ⟨357, true, (49209/250000)⟩⟩, ⟨.polynomial 22, [11, 60, 7, 62, 52], ⟨345, true, (149349/1000000)⟩⟩, ⟨.polynomial 23, [41, 63, 14, 13, 40], ⟨14, true, (487673/1000000)⟩⟩, ⟨.polynomial 51, [42, 38, 15, 66, 41], ⟨16, true, (342469/1000000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (342469/1000000)⟩, ⟨14, true, (487673/1000000)⟩, ⟨345, true, (149349/1000000)⟩, ⟨357, true, (49209/250000)⟩, ⟨45, true, (17917/62500)⟩, ⟨148, true, (149323/500000)⟩, ⟨48, true, (268771/1000000)⟩, ⟨45, true, (69587/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [43, 61, 16, 13, 42], ⟨17, true, (160783/500000)⟩⟩, ⟨.polynomial 52, [44, 45, 17, 13, 43], ⟨18, true, (262829/500000)⟩⟩, ⟨.polynomial 53, [2, 24, 71, 41, 31], ⟨168, true, (50939/200000)⟩⟩, ⟨.polynomial 54, [70, 41, 69, 42, 24], ⟨356, true, (81483/500000)⟩⟩, ⟨.polynomial 55, [29, 1, 27, 43, 28], ⟨568, true, (28459/125000)⟩⟩, ⟨.polynomial 56, [20, 74, 10, 16, 73, 5, 61], ⟨46, true, (197403/1000000)⟩⟩, ⟨.polynomial 34, [8, 5, 71, 24, 21, 76, 48], ⟨47, true, (57367/200000)⟩⟩, ⟨.polynomial 57, [9, 5, 72, 24, 21, 13, 61], ⟨58, true, (540727/1000000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (540727/1000000)⟩, ⟨47, true, (57367/200000)⟩, ⟨46, true, (197403/1000000)⟩, ⟨568, true, (28459/125000)⟩, ⟨356, true, (81483/500000)⟩, ⟨168, true, (50939/200000)⟩, ⟨18, true, (262829/500000)⟩, ⟨17, true, (160783/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (540727/1000000)⟩, ⟨47, true, (57367/200000)⟩, ⟨46, true, (197403/1000000)⟩, ⟨568, true, (28459/125000)⟩, ⟨356, true, (81483/500000)⟩, ⟨168, true, (50939/200000)⟩, ⟨17, true, (160783/500000)⟩, ⟨14, true, (487673/1000000)⟩, ⟨345, true, (149349/1000000)⟩, ⟨357, true, (49209/250000)⟩, ⟨45, true, (17917/62500)⟩, ⟨148, true, (149323/500000)⟩, ⟨48, true, (268771/1000000)⟩, ⟨368, true, (119971/1000000)⟩, ⟨346, true, (27923/200000)⟩, ⟨36, true, (84851/500000)⟩, ⟨137, true, (93971/200000)⟩, ⟨135, true, (763887/1000000)⟩, ⟨134, true, (115437/200000)⟩, ⟨15, true, (49209/100000)⟩, ⟨468, true, (64977/500000)⟩, ⟨146, false, (460799/1000000)⟩, ⟨456, true, (149537/1000000)⟩, ⟨56, false, (120431/250000)⟩, ⟨467, true, (179833/1000000)⟩, ⟨567, true, (121229/1000000)⟩, ⟨156, true, (25711/50000)⟩, ⟨146, true, (17471/50000)⟩, ⟨345, false, (13331/50000)⟩, ⟨135, false, (107333/125000)⟩, ⟨13, true, (482871/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨138, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 31, 32, 33, 37, 41, 46, 47, 48, 49, 50, 51, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [10, 43, 22, 30, 2, 17, 31], ⟨56, true, (34627/100000)⟩⟩, ⟨.polynomial 40, [24, 32, 11, 44, 23, 31, 18], ⟨46, false, (81313/250000)⟩⟩, ⟨.polynomial 35, [4, 18, 26, 32, 3, 45, 33], ⟨67, true, (143039/500000)⟩⟩, ⟨.polynomial 25, [23, 33, 48, 21, 15, 46, 35], ⟨46, true, (204963/1000000)⟩⟩, ⟨.polynomial 25, [2, 36, 49, 22, 16, 47, 34], ⟨468, false, (301841/1000000)⟩⟩, ⟨.polynomial 58, [8, 35, 50, 22, 5, 48, 28], ⟨138, true, (240039/500000)⟩⟩, ⟨.polynomial 58, [29, 38, 51, 23, 6, 49, 36], ⟨568, false, (87419/200000)⟩⟩, ⟨.polynomial 26, [18, 11, 1, 29, 51, 33, 38], ⟨568, true, (233399/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (233399/1000000)⟩, ⟨568, false, (87419/200000)⟩, ⟨138, true, (240039/500000)⟩, ⟨468, false, (301841/1000000)⟩, ⟨46, true, (204963/1000000)⟩, ⟨67, true, (143039/500000)⟩, ⟨46, false, (81313/250000)⟩, ⟨56, true, (34627/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 45, [13, 48, 28, 45, 19, 33, 29], ⟨578, true, (781/5000)⟩⟩, ⟨.polynomial 41, [17, 14, 48, 52, 53, 35, 30], ⟨358, true, (2051/10000)⟩⟩, ⟨.polynomial 8, [49, 26, 0, 48, 54, 47, 38], ⟨178, true, (267871/1000000)⟩⟩, ⟨.polynomial 10, [28, 56, 30, 24, 41, 3, 47], ⟨168, true, (276989/1000000)⟩⟩, ⟨.polynomial 29, [27, 8, 26], ⟨34, true, (12857/25000)⟩⟩, ⟨.polynomial 46, [28, 12, 17], ⟨35, true, (339469/500000)⟩⟩, ⟨.polynomial 36, [29, 11, 56], ⟨37, true, (27439/50000)⟩⟩, ⟨.polynomial 37, [30, 60, 28], ⟨38, true, (382673/1000000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (382673/1000000)⟩, ⟨37, true, (27439/50000)⟩, ⟨35, true, (339469/500000)⟩, ⟨34, true, (12857/25000)⟩, ⟨168, true, (276989/1000000)⟩, ⟨178, true, (267871/1000000)⟩, ⟨358, true, (2051/10000)⟩, ⟨578, true, (781/5000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 11, [62, 22, 53], ⟨15, true, (253783/500000)⟩⟩, ⟨.polynomial 59, [40, 62, 10], ⟨58, false, (825819/1000000)⟩⟩, ⟨.polynomial 33, [32, 61, 45], ⟨134, true, (116407/200000)⟩⟩, ⟨.polynomial 47, [23, 62, 45], ⟨135, true, (385093/500000)⟩⟩, ⟨.polynomial 47, [49, 24, 63], ⟨156, false, (301349/500000)⟩⟩, ⟨.polynomial 12, [64, 34, 9], ⟨138, true, (12249/25000)⟩⟩, ⟨.polynomial 60, [43, 17, 10], ⟨148, false, (485651/1000000)⟩⟩, ⟨.polynomial 61, [2, 16, 11], ⟨158, false, (190701/250000)⟩⟩]
def state53 : List Endpoint := [⟨158, false, (190701/250000)⟩, ⟨148, false, (485651/1000000)⟩, ⟨138, true, (12249/25000)⟩, ⟨156, false, (301349/500000)⟩, ⟨135, true, (385093/500000)⟩, ⟨134, true, (116407/200000)⟩, ⟨58, false, (825819/1000000)⟩, ⟨15, true, (253783/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 13, [61, 15, 13], ⟨158, true, (517071/1000000)⟩⟩, ⟨.polynomial 62, [35, 48], ⟨456, true, (474/3125)⟩⟩, ⟨.polynomial 14, [9], ⟨13, true, (253783/500000)⟩⟩, ⟨.polynomial 16, [35], ⟨135, false, (850651/1000000)⟩⟩, ⟨.polynomial 16, [8], ⟨345, false, (114907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 42, 74, 44, 36, 10, 40], ⟨146, true, (192901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [65, 43, 75, 45, 13, 10, 5], ⟨156, true, (276923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [66, 44, 76, 46, 77, 40, 22], ⟨567, true, (129229/1000000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (129229/1000000)⟩, ⟨156, true, (276923/500000)⟩, ⟨146, true, (192901/500000)⟩, ⟨345, false, (114907/500000)⟩, ⟨135, false, (850651/1000000)⟩, ⟨13, true, (253783/500000)⟩, ⟨456, true, (474/3125)⟩, ⟨158, true, (517071/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨567, true, (129229/1000000)⟩, ⟨156, true, (276923/500000)⟩, ⟨146, true, (192901/500000)⟩, ⟨345, false, (114907/500000)⟩, ⟨135, false, (850651/1000000)⟩, ⟨13, true, (253783/500000)⟩, ⟨456, true, (474/3125)⟩, ⟨158, false, (190701/250000)⟩, ⟨148, false, (485651/1000000)⟩, ⟨138, true, (12249/25000)⟩, ⟨135, true, (385093/500000)⟩, ⟨134, true, (116407/200000)⟩, ⟨58, false, (825819/1000000)⟩, ⟨15, true, (253783/500000)⟩, ⟨38, true, (382673/1000000)⟩, ⟨37, true, (27439/50000)⟩, ⟨35, true, (339469/500000)⟩, ⟨34, true, (12857/25000)⟩, ⟨168, true, (276989/1000000)⟩, ⟨178, true, (267871/1000000)⟩, ⟨358, true, (2051/10000)⟩, ⟨46, true, (204963/1000000)⟩, ⟨67, true, (143039/500000)⟩, ⟨356, true, (81483/500000)⟩, ⟨17, true, (160783/500000)⟩, ⟨14, true, (487673/1000000)⟩, ⟨345, true, (149349/1000000)⟩, ⟨148, true, (149323/500000)⟩, ⟨48, true, (268771/1000000)⟩, ⟨368, true, (119971/1000000)⟩, ⟨36, true, (84851/500000)⟩, ⟨137, true, (93971/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 29, 36, 38, 39, 40, 43, 44, 45, 47, 48, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 29, 45, 30, 24, 31, 19], ⟨167, true, (312711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [35, 38, 25, 47, 18, 27, 12], ⟨347, true, (130871/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [36, 39, 26, 48, 18, 12], ⟨357, true, (204197/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [37, 40, 27, 49, 8, 7], ⟨137, false, (539397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [38, 41, 28, 50, 18, 24, 13], ⟨378, true, (135131/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 42, 29, 51, 26, 11, 7], ⟨467, true, (96089/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [40, 43, 30, 52, 34, 45, 33], ⟨478, true, (29349/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [11, 8, 50, 30, 12, 20], ⟨16, true, (385959/1000000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (385959/1000000)⟩, ⟨478, true, (29349/200000)⟩, ⟨467, true, (96089/500000)⟩, ⟨378, true, (135131/500000)⟩, ⟨137, false, (539397/1000000)⟩, ⟨357, true, (204197/1000000)⟩, ⟨347, true, (130871/500000)⟩, ⟨167, true, (312711/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [12, 45, 39, 5, 13, 21], ⟨17, true, (83961/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [13, 46, 40, 6, 13], ⟨157, false, (176599/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [6, 9, 52, 53, 15, 25], ⟨36, true, (182129/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 10, 53, 54, 47, 24, 57], ⟨56, false, (470707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 11, 54, 55, 23, 10], ⟨346, true, (145479/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 12, 55, 56, 23, 10], ⟨356, true, (83999/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [10, 13, 56, 57, 23, 9], ⟨368, true, (131073/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 14, 57, 58, 47, 53], ⟨146, false, (57043/125000)⟩⟩]
def state56 : List Endpoint := [⟨146, false, (57043/125000)⟩, ⟨368, true, (131073/1000000)⟩, ⟨356, true, (83999/500000)⟩, ⟨346, true, (145479/1000000)⟩, ⟨56, false, (470707/1000000)⟩, ⟨36, true, (182129/1000000)⟩, ⟨157, false, (176599/1000000)⟩, ⟨17, true, (83961/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 15, 58, 59, 60, 43, 9], ⟨468, true, (68861/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 16, 59, 60, 21, 7], ⟨156, false, (58777/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [14, 17, 60, 61, 14], ⟨167, false, (353397/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, true⟩, [1, 18, 19, 56, 31, 52, 64], ⟨78, false, (332213/500000)⟩⟩, ⟨.polynomial 17, [9, 41, 7], ⟨34, true, (532571/1000000)⟩⟩, ⟨.polynomial 43, [10, 43, 63], ⟨37, true, (561207/1000000)⟩⟩, ⟨.polynomial 18, [68, 13, 59], ⟨15, true, (130461/250000)⟩⟩, ⟨.polynomial 30, [10, 66, 25], ⟨134, true, (624281/1000000)⟩⟩]
def state57 : List Endpoint := [⟨134, true, (624281/1000000)⟩, ⟨15, true, (130461/250000)⟩, ⟨37, true, (561207/1000000)⟩, ⟨34, true, (532571/1000000)⟩, ⟨78, false, (332213/500000)⟩, ⟨167, false, (353397/1000000)⟩, ⟨156, false, (58777/100000)⟩, ⟨468, true, (68861/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [10, 67, 25], ⟨135, true, (203711/250000)⟩⟩, ⟨.polynomial 19, [68, 67, 24], ⟨137, true, (498711/1000000)⟩⟩, ⟨.polynomial 38, [69, 11, 44], ⟨138, true, (250531/500000)⟩⟩, ⟨.polynomial 63, [15, 60, 4, 72, 19], ⟨58, false, (158517/200000)⟩⟩, ⟨.polynomial 64, [7, 3, 33, 54, 60], ⟨35, true, (707027/1000000)⟩⟩, ⟨.polynomial 31, [34, 71, 7, 72, 25], ⟨36, true, (11517/62500)⟩⟩, ⟨.polynomial 2, [56, 3, 74, 5, 62], ⟨358, true, (41779/200000)⟩⟩, ⟨.polynomial 3, [6, 73, 28, 74, 27], ⟨356, true, (175697/1000000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (175697/1000000)⟩, ⟨358, true, (41779/200000)⟩, ⟨36, true, (11517/62500)⟩, ⟨35, true, (707027/1000000)⟩, ⟨58, false, (158517/200000)⟩, ⟨138, true, (250531/500000)⟩, ⟨137, true, (498711/1000000)⟩, ⟨135, true, (203711/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨356, true, (175697/1000000)⟩, ⟨358, true, (41779/200000)⟩, ⟨36, true, (11517/62500)⟩, ⟨35, true, (707027/1000000)⟩, ⟨58, false, (158517/200000)⟩, ⟨138, true, (250531/500000)⟩, ⟨137, true, (498711/1000000)⟩, ⟨135, true, (203711/250000)⟩, ⟨134, true, (624281/1000000)⟩, ⟨15, true, (130461/250000)⟩, ⟨37, true, (561207/1000000)⟩, ⟨34, true, (532571/1000000)⟩, ⟨78, false, (332213/500000)⟩, ⟨167, false, (353397/1000000)⟩, ⟨468, true, (68861/500000)⟩, ⟨146, false, (57043/125000)⟩, ⟨56, false, (470707/1000000)⟩, ⟨467, true, (96089/500000)⟩, ⟨167, true, (312711/1000000)⟩, ⟨567, true, (129229/1000000)⟩, ⟨156, true, (276923/500000)⟩, ⟨345, false, (114907/500000)⟩, ⟨135, false, (850651/1000000)⟩, ⟨13, true, (253783/500000)⟩, ⟨158, false, (190701/250000)⟩, ⟨148, false, (485651/1000000)⟩, ⟨168, true, (276989/1000000)⟩, ⟨46, true, (204963/1000000)⟩, ⟨14, true, (487673/1000000)⟩, ⟨345, true, (149349/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 26, 31, 32, 33, 35, 36, 37, 39, 40, 50, 53, 57, 58, 64, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [11, 37, 28, 29, 30], ⟨45, true, (153551/500000)⟩⟩, ⟨.polynomial 21, [12, 36, 0, 40, 22], ⟨48, true, (169897/500000)⟩⟩, ⟨.polynomial 4, [10, 37, 41, 39, 27], ⟨345, true, (86487/500000)⟩⟩, ⟨.polynomial 4, [11, 38, 42, 40, 24], ⟨148, true, (73107/200000)⟩⟩, ⟨.polynomial 6, [7, 37, 45, 11, 36], ⟨357, true, (13403/62500)⟩⟩, ⟨.polynomial 65, [2, 25, 5, 42, 27], ⟨456, true, (85123/500000)⟩⟩, ⟨.polynomial 22, [13, 41, 7, 43, 30], ⟨345, true, (175749/1000000)⟩⟩, ⟨.polynomial 23, [30, 44, 16, 15, 29], ⟨14, true, (549447/1000000)⟩⟩]
def state59 : List Endpoint := [⟨14, true, (549447/1000000)⟩, ⟨345, true, (175749/1000000)⟩, ⟨456, true, (85123/500000)⟩, ⟨357, true, (13403/62500)⟩, ⟨148, true, (73107/200000)⟩, ⟨345, true, (86487/500000)⟩, ⟨48, true, (169897/500000)⟩, ⟨45, true, (153551/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [39, 38, 31, 4, 0], ⟨138, false, (32521/50000)⟩⟩, ⟨.polynomial 51, [32, 29, 18, 47, 31], ⟨16, true, (1211/3125)⟩⟩, ⟨.polynomial 24, [33, 43, 19, 16, 32], ⟨17, true, (45179/125000)⟩⟩, ⟨.polynomial 67, [3, 37, 1, 7, 42], ⟨146, true, (78047/200000)⟩⟩, ⟨.polynomial 67, [43, 27, 2, 8, 4], ⟨168, false, (367587/1000000)⟩⟩, ⟨.polynomial 68, [19, 9, 18, 47, 43], ⟨178, true, (79367/250000)⟩⟩, ⟨.polynomial 69, [51, 40, 10, 34, 29], ⟨158, true, (30649/50000)⟩⟩, ⟨.polynomial 70, [31, 30, 5, 9, 35], ⟨46, false, (134361/500000)⟩⟩]
def state60 : List Endpoint := [⟨46, false, (134361/500000)⟩, ⟨158, true, (30649/50000)⟩, ⟨178, true, (79367/250000)⟩, ⟨168, false, (367587/1000000)⟩, ⟨146, true, (78047/200000)⟩, ⟨17, true, (45179/125000)⟩, ⟨16, true, (1211/3125)⟩, ⟨138, false, (32521/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [43, 34, 6, 33, 31], ⟨67, true, (60729/200000)⟩⟩, ⟨.polynomial 72, [7, 31, 57, 5, 4], ⟨46, true, (3049/12500)⟩⟩, ⟨.polynomial 72, [8, 32, 58, 6, 2], ⟨168, true, (16683/50000)⟩⟩, ⟨.polynomial 73, [2, 33, 59, 36, 3], ⟨678, true, (222129/1000000)⟩⟩, ⟨.polynomial 53, [36, 7, 60, 40, 10], ⟨568, false, (313579/1000000)⟩⟩, ⟨.polynomial 74, [11, 1, 61, 39, 8], ⟨67, true, (31329/100000)⟩⟩, ⟨.polynomial 55, [16, 3, 36, 42, 37], ⟨568, true, (36453/125000)⟩⟩, ⟨.polynomial 55, [38, 2, 17, 4, 43], ⟨468, false, (38953/250000)⟩⟩]
def state61 : List Endpoint := [⟨468, false, (38953/250000)⟩, ⟨568, true, (36453/125000)⟩, ⟨67, true, (31329/100000)⟩, ⟨568, false, (313579/1000000)⟩, ⟨678, true, (222129/1000000)⟩, ⟨168, true, (16683/50000)⟩, ⟨46, true, (3049/12500)⟩, ⟨67, true, (60729/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 75, [41, 5, 38, 42, 39], ⟨678, true, (234887/1000000)⟩⟩, ⟨.polynomial 76, [58, 0, 44, 11, 38], ⟨578, true, (177903/1000000)⟩⟩, ⟨.polynomial 77, [61, 7, 40, 11, 5], ⟨148, true, (92043/250000)⟩⟩, ⟨.polynomial 78, [20, 17, 64, 29, 34, 9, 43], ⟨134, true, (676163/1000000)⟩⟩, ⟨.polynomial 78, [21, 18, 65, 30, 35, 10, 58], ⟨56, true, (88287/200000)⟩⟩, ⟨.polynomial 79, [22, 7, 65, 31, 24, 11, 45], ⟨347, true, (66127/250000)⟩⟩, ⟨.polynomial 80, [23, 70, 65, 32, 69, 1, 14], ⟨358, true, (277369/1000000)⟩⟩, ⟨.polynomial 81, [65, 33, 37, 13, 1, 21, 61], ⟨67, true, (334653/1000000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (334653/1000000)⟩, ⟨358, true, (277369/1000000)⟩, ⟨347, true, (66127/250000)⟩, ⟨56, true, (88287/200000)⟩, ⟨134, true, (676163/1000000)⟩, ⟨148, true, (92043/250000)⟩, ⟨578, true, (177903/1000000)⟩, ⟨678, true, (234887/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (334653/1000000)⟩, ⟨358, true, (277369/1000000)⟩, ⟨134, true, (676163/1000000)⟩, ⟨148, true, (92043/250000)⟩, ⟨578, true, (177903/1000000)⟩, ⟨468, false, (38953/250000)⟩, ⟨568, true, (36453/125000)⟩, ⟨168, true, (16683/50000)⟩, ⟨158, true, (30649/50000)⟩, ⟨178, true, (79367/250000)⟩, ⟨17, true, (45179/125000)⟩, ⟨16, true, (1211/3125)⟩, ⟨138, false, (32521/50000)⟩, ⟨345, true, (175749/1000000)⟩, ⟨357, true, (13403/62500)⟩, ⟨48, true, (169897/500000)⟩, ⟨36, true, (11517/62500)⟩, ⟨58, false, (158517/200000)⟩, ⟨137, true, (498711/1000000)⟩, ⟨135, true, (203711/250000)⟩, ⟨37, true, (561207/1000000)⟩, ⟨78, false, (332213/500000)⟩, ⟨468, true, (68861/500000)⟩, ⟨146, false, (57043/125000)⟩, ⟨56, false, (470707/1000000)⟩, ⟨567, true, (129229/1000000)⟩, ⟨135, false, (850651/1000000)⟩, ⟨13, true, (253783/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 4, 5, 6, 8, 9, 13, 17, 18, 21, 22, 23, 25, 27, 30, 34, 36, 38, 39, 42, 44, 46, 47, 48, 51, 54, 55, 62, 67, 68, 69, 70, 71, 72, 73] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [2, 34, 3, 16, 33, 11, 12], ⟨46, true, (256397/1000000)⟩⟩, ⟨.polynomial 82, [13, 25, 20, 35, 2, 12, 17], ⟨158, false, (666899/1000000)⟩⟩, ⟨.polynomial 82, [21, 36, 10, 18, 3, 13, 26], ⟨138, true, (9833/15625)⟩⟩, ⟨.polynomial 83, [17, 37, 7, 19, 4, 3, 27], ⟨378, true, (77303/250000)⟩⟩, ⟨.polynomial 84, [22, 38, 13, 20, 0, 15, 16], ⟨67, true, (172739/500000)⟩⟩, ⟨.polynomial 34, [18, 15, 36, 25, 7, 40, 31], ⟨47, true, (41583/125000)⟩⟩, ⟨.polynomial 85, [9, 26, 3, 0, 39, 16, 34], ⟨78, true, (124711/200000)⟩⟩, ⟨.polynomial 85, [35, 28, 10, 27, 40, 17, 4], ⟨47, false, (37949/100000)⟩⟩]
def state63 : List Endpoint := [⟨47, false, (37949/100000)⟩, ⟨78, true, (124711/200000)⟩, ⟨47, true, (41583/125000)⟩, ⟨67, true, (172739/500000)⟩, ⟨378, true, (77303/250000)⟩, ⟨138, true, (9833/15625)⟩, ⟨158, false, (666899/1000000)⟩, ⟨46, true, (256397/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 86, [6, 0, 11, 43, 37, 18, 39], ⟨78, false, (663901/1000000)⟩⟩, ⟨.polynomial 86, [40, 2, 12, 44, 38, 19, 7], ⟨47, true, (362611/1000000)⟩⟩, ⟨.polynomial 86, [8, 2, 41, 3, 39, 20, 13], ⟨57, false, (61787/500000)⟩⟩, ⟨.polynomial 87, [17, 1, 40, 6, 16, 0, 2], ⟨456, true, (178673/1000000)⟩⟩, ⟨.polynomial 88, [19, 2, 34, 22, 15, 7, 35], ⟨78, true, (652931/1000000)⟩⟩, ⟨.polynomial 88, [36, 4, 20, 3, 35, 23, 16], ⟨67, false, (14363/40000)⟩⟩, ⟨.polynomial 89, [2, 1, 39, 29, 44, 48, 31], ⟨467, true, (42701/200000)⟩⟩, ⟨.polynomial 35, [1, 43, 0, 42, 5, 47, 33], ⟨46, false, (234209/1000000)⟩⟩]
def state64 : List Endpoint := [⟨46, false, (234209/1000000)⟩, ⟨467, true, (42701/200000)⟩, ⟨67, false, (14363/40000)⟩, ⟨78, true, (652931/1000000)⟩, ⟨456, true, (178673/1000000)⟩, ⟨57, false, (61787/500000)⟩, ⟨47, true, (362611/1000000)⟩, ⟨78, false, (663901/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 15) (u := 0) (low := (256397/1000000)) (high := (234209/1000000))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmp
