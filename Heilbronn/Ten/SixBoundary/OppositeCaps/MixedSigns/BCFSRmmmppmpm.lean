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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpp

/-! The scalar contradiction of the BC/FS route Rmmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmpm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-132277464399/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1157777988883/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10421617779829/276100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((96000003/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70076203653/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((10605593479829/276100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-8727498899/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1323522988883/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (95847381/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10524993257/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10524993257/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142348999/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142348999/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52345970749/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52345970749/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1197455277657/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1197455277657/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (95847381/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((95847381/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1039544656743/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1039544656743/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(1,[234, 126]), (-1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 4 2 5 1 7
def clause : Clause := [[(1,[125, 347]), (-1,[157, 234]), (-1,[127, 345]), (-1,[257, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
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
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 52, 60, 53, 14], ⟨15, true, (108087/1000000)⟩⟩, ⟨.polynomial 1, [66, 45, 64, 47, 4], ⟨24, true, (187983/1000000)⟩⟩, ⟨.polynomial 2, [51, 47, 50, 48, 12], ⟨126, true, (105897/1000000)⟩⟩, ⟨.polynomial 3, [64, 40, 61, 43, 21], ⟨358, true, (119151/1000000)⟩⟩, ⟨.polynomial 4, [66, 39, 63, 43, 20], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 5, [65, 42, 63, 44, 23], ⟨138, true, (178109/1000000)⟩⟩, ⟨.polynomial 6, [67, 41, 65, 42, 22], ⟨356, true, (159429/1000000)⟩⟩, ⟨.polynomial 7, [5, 38, 64, 51, 14], ⟨48, true, (138149/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (138149/1000000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨138, true, (178109/1000000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨126, true, (105897/1000000)⟩, ⟨24, true, (187983/1000000)⟩, ⟨15, true, (108087/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 39, 52, 41, 15], ⟨148, true, (353/2000)⟩⟩, ⟨.polynomial 9, [69, 42, 8, 48, 11], ⟨14, true, (571/4000)⟩⟩, ⟨.polynomial 10, [56, 38, 53, 40, 10], ⟨127, true, (31219/250000)⟩⟩, ⟨.polynomial 11, [50, 67, 46, 68, 6, 10, 28], ⟨146, true, (36271/200000)⟩⟩, ⟨.polynomial 12, [51, 67, 42, 73, 50, 11, 25], ⟨137, true, (167063/1000000)⟩⟩, ⟨.polynomial 13, [73, 58, 48, 11, 72, 59, 23], ⟨16, true, (66193/500000)⟩⟩, ⟨.polynomial 14, [54, 78, 71, 62, 75, 59, 32], ⟨256, true, (30683/250000)⟩⟩, ⟨.polynomial 15, [55, 78, 72, 62, 76, 59, 33], ⟨258, true, (305739/1000000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (305739/1000000)⟩, ⟨256, true, (30683/250000)⟩, ⟨16, true, (66193/500000)⟩, ⟨137, true, (167063/1000000)⟩, ⟨146, true, (36271/200000)⟩, ⟨127, true, (31219/250000)⟩, ⟨14, true, (571/4000)⟩, ⟨148, true, (353/2000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [44, 66, 5, 56, 58, 55, 21], ⟨347, true, (98227/1000000)⟩⟩, ⟨.polynomial 17, [15, 10, 62, 78, 81, 57, 26], ⟨46, true, (140769/1000000)⟩⟩, ⟨.polynomial 18, [63, 12, 59, 57, 62, 53, 26], ⟨468, true, (3939/31250)⟩⟩, ⟨.polynomial 19, [65, 53, 10, 67, 63, 54, 22], ⟨346, true, (102827/1000000)⟩⟩, ⟨.polynomial 20, [86, 50, 62, 10, 75, 66, 20], ⟨27, true, (147831/1000000)⟩⟩, ⟨.polynomial 21, [77, 51, 47, 11, 76, 9, 21], ⟨67, true, (49849/500000)⟩⟩, ⟨.polynomial 22, [83, 52, 21, 5, 82, 54, 24], ⟨47, true, (14419/125000)⟩⟩, ⟨.polynomial 23, [67, 78, 15, 65, 86, 55, 44], ⟨578, true, (23457/250000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (23457/250000)⟩, ⟨47, true, (14419/125000)⟩, ⟨67, true, (49849/500000)⟩, ⟨27, true, (147831/1000000)⟩, ⟨346, true, (102827/1000000)⟩, ⟨468, true, (3939/31250)⟩, ⟨46, true, (140769/1000000)⟩, ⟨347, true, (98227/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [20, 10, 78, 59, 82, 53, 41], ⟨168, true, (136409/1000000)⟩⟩, ⟨.polynomial 25, [56, 14, 9, 55, 69, 53, 32], ⟨178, true, (95643/1000000)⟩⟩, ⟨.polynomial 26, [66, 77, 83, 60, 87, 7, 44], ⟨568, true, (30067/200000)⟩⟩, ⟨.polynomial 27, [6, 82, 69], ⟨25, true, (333831/1000000)⟩⟩, ⟨.polynomial 28, [87, 10, 8], ⟨34, true, (84149/250000)⟩⟩, ⟨.polynomial 29, [46, 88, 22], ⟨56, false, (312033/500000)⟩⟩, ⟨.polynomial 30, [89, 16, 65], ⟨13, true, (159193/500000)⟩⟩, ⟨.polynomial 31, [8, 86, 63], ⟨45, true, (37669/125000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (37669/125000)⟩, ⟨13, true, (159193/500000)⟩, ⟨56, false, (312033/500000)⟩, ⟨34, true, (84149/250000)⟩, ⟨25, true, (333831/1000000)⟩, ⟨568, true, (30067/200000)⟩, ⟨178, true, (95643/1000000)⟩, ⟨168, true, (136409/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 10, 58], ⟨56, true, (142849/500000)⟩⟩, ⟨.polynomial 33, [81, 78, 13], ⟨234, true, (288827/1000000)⟩⟩, ⟨.polynomial 34, [82, 19, 27], ⟨235, true, (375161/1000000)⟩⟩, ⟨.polynomial 35, [83, 32, 70], ⟨123, true, (291897/1000000)⟩⟩, ⟨.polynomial 36, [81, 77, 17], ⟨248, true, (19503/62500)⟩⟩, ⟨.polynomial 37, [79, 26, 65], ⟨125, true, (77719/250000)⟩⟩, ⟨.polynomial 38, [23, 79, 11], ⟨258, true, (366067/1000000)⟩⟩, ⟨.polynomial 39, [36, 80, 14], ⟨128, true, (167653/500000)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (167653/500000)⟩, ⟨258, true, (366067/1000000)⟩, ⟨125, true, (77719/250000)⟩, ⟨248, true, (19503/62500)⟩, ⟨123, true, (291897/1000000)⟩, ⟨235, true, (375161/1000000)⟩, ⟨234, true, (288827/1000000)⟩, ⟨56, true, (142849/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [68, 16, 14], ⟨158, true, (282471/1000000)⟩⟩, ⟨.polynomial 41, [66, 11], ⟨59, true, (68/625)⟩⟩, ⟨.polynomial 42, [75], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [63, 85, 98, 22, 65, 52], ⟨237, false, (300739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 86, 99, 23, 105, 9], ⟨357, true, (18013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [62, 38, 12, 104, 56, 46], ⟨569, false, (656177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [62, 81, 32, 105, 63, 45], ⟨56, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [63, 82, 33, 106, 18, 86], ⟨346, true, (109067/1000000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (109067/1000000)⟩, ⟨56, false, (76781/125000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨357, true, (18013/125000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (68/625)⟩, ⟨158, true, (282471/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨346, true, (109067/1000000)⟩, ⟨56, false, (76781/125000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨357, true, (18013/125000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (68/625)⟩, ⟨158, true, (282471/1000000)⟩, ⟨128, true, (167653/500000)⟩, ⟨258, true, (366067/1000000)⟩, ⟨125, true, (77719/250000)⟩, ⟨248, true, (19503/62500)⟩, ⟨123, true, (291897/1000000)⟩, ⟨235, true, (375161/1000000)⟩, ⟨234, true, (288827/1000000)⟩, ⟨45, true, (37669/125000)⟩, ⟨13, true, (159193/500000)⟩, ⟨34, true, (84149/250000)⟩, ⟨25, true, (333831/1000000)⟩, ⟨168, true, (136409/1000000)⟩, ⟨46, true, (140769/1000000)⟩, ⟨256, true, (30683/250000)⟩, ⟨16, true, (66193/500000)⟩, ⟨137, true, (167063/1000000)⟩, ⟨127, true, (31219/250000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨24, true, (187983/1000000)⟩, ⟨15, true, (108087/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 30, 33, 34, 35, 37, 41, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 93, 94, 96, 99, 100, 103, 106, 107, 109, 111, 112, 113, 115] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 0, 65, 67, 18, 73, 15], ⟨56, true, (362047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [39, 1, 66, 68, 13, 67], ⟨126, true, (21543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [40, 2, 67, 69, 12, 61, 58], ⟨156, true, (30659/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [41, 3, 68, 70, 67, 6, 58], ⟨567, true, (100201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [41, 29, 25, 71, 15, 64, 58], ⟨468, true, (69689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 63, 3, 72, 14, 31, 12], ⟨568, true, (176957/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [40, 1, 69, 71, 72, 14], ⟨126, true, (113831/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 59, 31, 71, 21, 69, 68], ⟨347, true, (88431/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (88431/500000)⟩, ⟨126, true, (113831/1000000)⟩, ⟨568, true, (176957/1000000)⟩, ⟨468, true, (69689/500000)⟩, ⟨567, true, (100201/1000000)⟩, ⟨156, true, (30659/100000)⟩, ⟨126, true, (21543/200000)⟩, ⟨56, true, (362047/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 60, 61, 63, 35, 26, 84], ⟨27, true, (148513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 61, 62, 64, 26, 82, 25], ⟨37, true, (5992/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 62, 63, 65, 30, 9, 32], ⟨67, true, (21467/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [40, 63, 64, 66, 25, 24, 23], ⟨237, true, (151803/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 61, 62, 8, 40, 34, 81], ⟨17, true, (1259/12500)⟩⟩, ⟨.polynomial 43, [24, 59], ⟨48, true, (110109/500000)⟩⟩, ⟨.polynomial 44, [87, 56], ⟨58, true, (389011/1000000)⟩⟩, ⟨.polynomial 45, [6, 85, 79], ⟨25, true, (334513/1000000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (334513/1000000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨48, true, (110109/500000)⟩, ⟨17, true, (1259/12500)⟩, ⟨237, true, (151803/500000)⟩, ⟨67, true, (21467/125000)⟩, ⟨37, true, (5992/15625)⟩, ⟨27, true, (148513/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [60, 88, 15], ⟨356, false, (52681/125000)⟩⟩, ⟨.polynomial 47, [87, 6, 13], ⟨56, true, (364937/1000000)⟩⟩, ⟨.polynomial 48, [85, 83, 18], ⟨234, true, (295067/1000000)⟩⟩, ⟨.polynomial 49, [86, 12, 77], ⟨123, true, (299831/1000000)⟩⟩, ⟨.polynomial 50, [85, 83, 15], ⟨248, true, (162689/500000)⟩⟩, ⟨.polynomial 51, [42, 84, 15], ⟨258, true, (392689/1000000)⟩⟩, ⟨.polynomial 52, [15, 85, 41], ⟨128, true, (8581/25000)⟩⟩, ⟨.polynomial 53, [19, 73, 72], ⟨569, true, (286201/1000000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (286201/1000000)⟩, ⟨128, true, (8581/25000)⟩, ⟨258, true, (392689/1000000)⟩, ⟨248, true, (162689/500000)⟩, ⟨123, true, (299831/1000000)⟩, ⟨234, true, (295067/1000000)⟩, ⟨56, true, (364937/1000000)⟩, ⟨356, false, (52681/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [40, 9, 95, 52, 68], ⟨18, true, (175713/1000000)⟩⟩, ⟨.polynomial 0, [98, 94, 41, 31, 66], ⟨15, true, (118471/1000000)⟩⟩, ⟨.polynomial 55, [92, 89, 91, 3, 60], ⟨126, true, (114949/1000000)⟩⟩, ⟨.polynomial 56, [8, 83, 93, 89, 32], ⟨245, true, (195121/1000000)⟩⟩, ⟨.polynomial 8, [94, 82, 7, 84, 63], ⟨148, true, (195253/1000000)⟩⟩, ⟨.polynomial 9, [45, 85, 3, 90, 59], ⟨14, true, (160469/1000000)⟩⟩, ⟨.polynomial 57, [102, 27, 12, 88, 13], ⟨16, true, (18523/125000)⟩⟩, ⟨.polynomial 58, [11, 101, 54, 15, 19, 5, 75], ⟨127, true, (136609/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (136609/1000000)⟩, ⟨16, true, (18523/125000)⟩, ⟨14, true, (160469/1000000)⟩, ⟨148, true, (195253/1000000)⟩, ⟨245, true, (195121/1000000)⟩, ⟨126, true, (114949/1000000)⟩, ⟨15, true, (118471/1000000)⟩, ⟨18, true, (175713/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (136609/1000000)⟩, ⟨16, true, (18523/125000)⟩, ⟨14, true, (160469/1000000)⟩, ⟨148, true, (195253/1000000)⟩, ⟨245, true, (195121/1000000)⟩, ⟨126, true, (114949/1000000)⟩, ⟨15, true, (118471/1000000)⟩, ⟨18, true, (175713/1000000)⟩, ⟨569, true, (286201/1000000)⟩, ⟨258, true, (392689/1000000)⟩, ⟨248, true, (162689/500000)⟩, ⟨56, true, (364937/1000000)⟩, ⟨25, true, (334513/1000000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨48, true, (110109/500000)⟩, ⟨17, true, (1259/12500)⟩, ⟨37, true, (5992/15625)⟩, ⟨347, true, (88431/500000)⟩, ⟨568, true, (176957/1000000)⟩, ⟨156, true, (30659/100000)⟩, ⟨56, false, (76781/125000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨45, true, (37669/125000)⟩, ⟨13, true, (159193/500000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 19, 22, 24, 26, 29, 33, 34, 36, 37, 47, 48, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 12, [58, 67, 51, 70, 17, 6, 38], ⟨137, true, (91431/500000)⟩⟩, ⟨.polynomial 59, [5, 66, 53, 73, 11, 12, 32], ⟨46, true, (173397/1000000)⟩⟩, ⟨.polynomial 14, [61, 74, 26, 66, 72, 64, 45], ⟨256, true, (125233/1000000)⟩⟩, ⟨.polynomial 19, [66, 58, 6, 67, 13, 59, 33], ⟨346, true, (110043/1000000)⟩⟩, ⟨.polynomial 20, [16, 55, 65, 6, 71, 67, 32], ⟨27, true, (2499/15625)⟩⟩, ⟨.polynomial 22, [75, 56, 11, 22, 30, 58, 34], ⟨47, true, (32831/250000)⟩⟩, ⟨.polynomial 23, [16, 73, 20, 67, 77, 59, 52], ⟨578, true, (111141/1000000)⟩⟩, ⟨.polynomial 24, [34, 8, 20, 63, 75, 26, 49], ⟨168, true, (159011/1000000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (159011/1000000)⟩, ⟨578, true, (111141/1000000)⟩, ⟨47, true, (32831/250000)⟩, ⟨27, true, (2499/15625)⟩, ⟨346, true, (110043/1000000)⟩, ⟨256, true, (125233/1000000)⟩, ⟨46, true, (173397/1000000)⟩, ⟨137, true, (91431/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [60, 8, 17, 59, 18, 58, 41], ⟨178, true, (23039/200000)⟩⟩, ⟨.polynomial 27, [4, 76, 70], ⟨25, true, (21621/62500)⟩⟩, ⟨.polynomial 28, [79, 8, 6], ⟨34, true, (9411/25000)⟩⟩, ⟨.polynomial 30, [80, 12, 67], ⟨13, true, (41773/125000)⟩⟩, ⟨.polynomial 31, [6, 79, 65], ⟨45, true, (79331/250000)⟩⟩, ⟨.polynomial 33, [77, 75, 9], ⟨234, true, (296043/1000000)⟩⟩, ⟨.polynomial 34, [78, 11, 40], ⟨235, true, (188831/500000)⟩⟩, ⟨.polynomial 35, [79, 20, 71], ⟨123, true, (300949/1000000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (300949/1000000)⟩, ⟨235, true, (188831/500000)⟩, ⟨234, true, (296043/1000000)⟩, ⟨45, true, (79331/250000)⟩, ⟨13, true, (41773/125000)⟩, ⟨34, true, (9411/25000)⟩, ⟨25, true, (21621/62500)⟩, ⟨178, true, (23039/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [13, 76, 34], ⟨258, true, (39519/100000)⟩⟩, ⟨.polynomial 39, [22, 77, 9], ⟨128, true, (4587/12500)⟩⟩, ⟨.polynomial 40, [68, 11, 9], ⟨158, true, (39917/125000)⟩⟩, ⟨.polynomial 41, [27, 39], ⟨59, true, (22871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 81, 87, 15, 9, 6, 79], ⟨347, true, (45213/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 82, 88, 16, 91, 6], ⟨357, true, (144441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [64, 48, 33, 91, 10, 28], ⟨16, true, (151711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [65, 1, 90, 39, 97, 13], ⟨27, true, (161223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (161223/1000000)⟩, ⟨16, true, (151711/1000000)⟩, ⟨357, true, (144441/1000000)⟩, ⟨347, true, (45213/250000)⟩, ⟨59, true, (22871/200000)⟩, ⟨158, true, (39917/125000)⟩, ⟨128, true, (4587/12500)⟩, ⟨258, true, (39519/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [65, 80, 1, 93, 66, 30], ⟨56, false, (122557/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 81, 2, 94, 14, 83], ⟨346, true, (114681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 81, 91, 95, 41, 25, 17], ⟨167, true, (116563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 1, 89, 91, 17, 97, 14], ⟨56, true, (375373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 2, 90, 92, 89, 6, 81], ⟨567, true, (12531/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [64, 55, 26, 93, 39, 86, 81], ⟨468, true, (142201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [64, 86, 35, 94, 13, 57, 11], ⟨568, true, (11641/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [63, 1, 91, 93, 94, 13], ⟨126, true, (29573/250000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (29573/250000)⟩, ⟨568, true, (11641/62500)⟩, ⟨468, true, (142201/1000000)⟩, ⟨567, true, (12531/125000)⟩, ⟨56, true, (375373/1000000)⟩, ⟨167, true, (116563/1000000)⟩, ⟨346, true, (114681/1000000)⟩, ⟨56, false, (122557/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 82, 83, 85, 21, 102, 20], ⟨37, true, (8013/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 83, 84, 86, 31, 5, 10], ⟨67, true, (192269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [62, 84, 85, 87, 48, 47, 41], ⟨78, true, (21833/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 85, 86, 88, 21, 20, 19], ⟨237, true, (155173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [64, 86, 87, 89, 98, 33, 4], ⟨267, true, (102509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 87, 88, 90, 11, 63, 93], ⟨367, true, (21513/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [59, 85, 86, 9, 44, 15, 104], ⟨17, true, (104931/1000000)⟩⟩, ⟨.polynomial 43, [49, 83], ⟨48, true, (114813/500000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (114813/500000)⟩, ⟨17, true, (104931/1000000)⟩, ⟨367, true, (21513/200000)⟩, ⟨267, true, (102509/1000000)⟩, ⟨237, true, (155173/500000)⟩, ⟨78, true, (21833/100000)⟩, ⟨67, true, (192269/1000000)⟩, ⟨37, true, (8013/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨48, true, (114813/500000)⟩, ⟨17, true, (104931/1000000)⟩, ⟨367, true, (21513/200000)⟩, ⟨267, true, (102509/1000000)⟩, ⟨237, true, (155173/500000)⟩, ⟨78, true, (21833/100000)⟩, ⟨67, true, (192269/1000000)⟩, ⟨37, true, (8013/20000)⟩, ⟨126, true, (29573/250000)⟩, ⟨568, true, (11641/62500)⟩, ⟨468, true, (142201/1000000)⟩, ⟨567, true, (12531/125000)⟩, ⟨167, true, (116563/1000000)⟩, ⟨346, true, (114681/1000000)⟩, ⟨56, false, (122557/200000)⟩, ⟨27, true, (161223/1000000)⟩, ⟨16, true, (151711/1000000)⟩, ⟨347, true, (45213/250000)⟩, ⟨59, true, (22871/200000)⟩, ⟨45, true, (79331/250000)⟩, ⟨168, true, (159011/1000000)⟩, ⟨578, true, (111141/1000000)⟩, ⟨256, true, (125233/1000000)⟩, ⟨46, true, (173397/1000000)⟩, ⟨137, true, (91431/500000)⟩, ⟨15, true, (118471/1000000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 27, 32, 33, 37, 38, 39, 46, 61, 62, 63, 66, 67, 68, 69, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 45, [15, 67, 61], ⟨25, true, (347223/1000000)⟩⟩, ⟨.polynomial 60, [70, 24, 14], ⟨34, true, (190539/500000)⟩⟩, ⟨.polynomial 61, [44, 9, 69], ⟨357, false, (76569/200000)⟩⟩, ⟨.polynomial 62, [72, 19, 59], ⟨13, true, (337711/1000000)⟩⟩, ⟨.polynomial 47, [71, 10, 15], ⟨56, true, (385517/1000000)⟩⟩, ⟨.polynomial 63, [72, 10, 26], ⟨58, true, (422471/1000000)⟩⟩, ⟨.polynomial 48, [70, 68, 19], ⟨234, true, (300681/1000000)⟩⟩, ⟨.polynomial 49, [71, 15, 63], ⟨123, true, (76073/250000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (76073/250000)⟩, ⟨234, true, (300681/1000000)⟩, ⟨58, true, (422471/1000000)⟩, ⟨56, true, (385517/1000000)⟩, ⟨13, true, (337711/1000000)⟩, ⟨357, false, (76569/200000)⟩, ⟨34, true, (190539/500000)⟩, ⟨25, true, (347223/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [70, 68, 18], ⟨248, true, (328201/1000000)⟩⟩, ⟨.polynomial 51, [31, 69, 18], ⟨258, true, (404489/1000000)⟩⟩, ⟨.polynomial 52, [18, 70, 30], ⟨128, true, (370303/1000000)⟩⟩, ⟨.polynomial 64, [61, 22, 23], ⟨156, true, (309811/1000000)⟩⟩, ⟨.polynomial 53, [23, 60, 59], ⟨569, true, (35781/125000)⟩⟩, ⟨.polynomial 65, [9, 8, 82, 38, 55], ⟨16, true, (161109/1000000)⟩⟩, ⟨.polynomial 54, [10, 8, 82, 39, 56], ⟨18, true, (200487/1000000)⟩⟩, ⟨.polynomial 0, [85, 81, 11, 33, 54], ⟨15, true, (15403/125000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (15403/125000)⟩, ⟨18, true, (200487/1000000)⟩, ⟨16, true, (161109/1000000)⟩, ⟨569, true, (35781/125000)⟩, ⟨156, true, (309811/1000000)⟩, ⟨128, true, (370303/1000000)⟩, ⟨258, true, (404489/1000000)⟩, ⟨248, true, (328201/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [79, 76, 78, 5, 50], ⟨126, true, (118763/1000000)⟩⟩, ⟨.polynomial 4, [15, 73, 86, 75, 58], ⟨346, true, (23067/200000)⟩⟩, ⟨.polynomial 56, [11, 72, 81, 77, 46], ⟨245, true, (98647/500000)⟩⟩, ⟨.polynomial 66, [26, 80, 86, 23, 16], ⟨27, true, (172713/1000000)⟩⟩, ⟨.polynomial 58, [12, 87, 44, 19, 24, 4, 62], ⟨127, true, (74179/500000)⟩⟩, ⟨.polynomial 12, [79, 88, 72, 91, 38, 5, 59], ⟨137, true, (23099/125000)⟩⟩, ⟨.polynomial 59, [3, 87, 74, 94, 13, 17, 55], ⟨46, true, (182913/1000000)⟩⟩, ⟨.polynomial 14, [82, 95, 42, 87, 93, 85, 66], ⟨256, true, (127021/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (127021/1000000)⟩, ⟨46, true, (182913/1000000)⟩, ⟨137, true, (23099/125000)⟩, ⟨127, true, (74179/500000)⟩, ⟨27, true, (172713/1000000)⟩, ⟨245, true, (98647/500000)⟩, ⟨346, true, (23067/200000)⟩, ⟨126, true, (118763/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [94, 75, 8, 41, 20, 77, 56], ⟨47, true, (67447/500000)⟩⟩, ⟨.polynomial 23, [16, 92, 25, 86, 96, 78, 71], ⟨578, true, (112789/1000000)⟩⟩, ⟨.polynomial 24, [56, 12, 20, 82, 94, 14, 68], ⟨168, true, (5167/31250)⟩⟩, ⟨.polynomial 25, [79, 6, 17, 78, 18, 77, 62], ⟨178, true, (118749/1000000)⟩⟩, ⟨.polynomial 27, [8, 95, 89], ⟨25, true, (358713/1000000)⟩⟩, ⟨.polynomial 28, [98, 6, 11], ⟨34, true, (24453/62500)⟩⟩, ⟨.polynomial 30, [99, 16, 86], ⟨13, true, (347109/1000000)⟩⟩, ⟨.polynomial 31, [6, 98, 84], ⟨45, true, (160447/500000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (160447/500000)⟩, ⟨13, true, (347109/1000000)⟩, ⟨34, true, (24453/62500)⟩, ⟨25, true, (358713/1000000)⟩, ⟨178, true, (118749/1000000)⟩, ⟨168, true, (5167/31250)⟩, ⟨578, true, (112789/1000000)⟩, ⟨47, true, (67447/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨45, true, (160447/500000)⟩, ⟨13, true, (347109/1000000)⟩, ⟨34, true, (24453/62500)⟩, ⟨25, true, (358713/1000000)⟩, ⟨178, true, (118749/1000000)⟩, ⟨168, true, (5167/31250)⟩, ⟨578, true, (112789/1000000)⟩, ⟨256, true, (127021/1000000)⟩, ⟨46, true, (182913/1000000)⟩, ⟨137, true, (23099/125000)⟩, ⟨27, true, (172713/1000000)⟩, ⟨346, true, (23067/200000)⟩, ⟨126, true, (118763/1000000)⟩, ⟨15, true, (15403/125000)⟩, ⟨18, true, (200487/1000000)⟩, ⟨569, true, (35781/125000)⟩, ⟨248, true, (328201/1000000)⟩, ⟨56, true, (385517/1000000)⟩, ⟨48, true, (114813/500000)⟩, ⟨17, true, (104931/1000000)⟩, ⟨367, true, (21513/200000)⟩, ⟨267, true, (102509/1000000)⟩, ⟨78, true, (21833/100000)⟩, ⟨37, true, (8013/20000)⟩, ⟨56, false, (122557/200000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 19, 23, 27, 32, 33, 34, 35, 37, 39, 46, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 67, [65, 22, 6], ⟨58, true, (424119/1000000)⟩⟩, ⟨.polynomial 33, [63, 61, 12], ⟨234, true, (60267/200000)⟩⟩, ⟨.polynomial 34, [64, 9, 30], ⟨235, true, (7589/20000)⟩⟩, ⟨.polynomial 35, [65, 15, 57], ⟨123, true, (304763/1000000)⟩⟩, ⟨.polynomial 39, [16, 62, 9], ⟨128, true, (377107/1000000)⟩⟩, ⟨.polynomial 40, [53, 11, 9], ⟨158, true, (162269/500000)⟩⟩, ⟨.polynomial 41, [21, 30], ⟨59, true, (114783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [51, 66, 72, 17, 9, 5, 64], ⟨347, true, (183561/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (183561/1000000)⟩, ⟨59, true, (114783/1000000)⟩, ⟨158, true, (162269/500000)⟩, ⟨128, true, (377107/1000000)⟩, ⟨123, true, (304763/1000000)⟩, ⟨235, true, (7589/20000)⟩, ⟨234, true, (60267/200000)⟩, ⟨58, true, (424119/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 67, 73, 18, 76, 5], ⟨357, true, (72341/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 68, 74, 19, 27, 25, 59], ⟨478, true, (28623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [51, 38, 27, 77, 11, 23], ⟨16, true, (82873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [52, 2, 76, 34, 83, 14], ⟨27, true, (173837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [52, 66, 1, 79, 53, 25], ⟨56, false, (122423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 67, 2, 80, 15, 69], ⟨346, true, (3649/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [54, 68, 3, 81, 13, 43, 8], ⟨568, true, (38213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 68, 78, 82, 34, 24, 19], ⟨167, true, (30073/250000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (30073/250000)⟩, ⟨568, true, (38213/200000)⟩, ⟨346, true, (3649/31250)⟩, ⟨56, false, (122423/200000)⟩, ⟨27, true, (173837/1000000)⟩, ⟨16, true, (82873/500000)⟩, ⟨478, true, (28623/200000)⟩, ⟨357, true, (72341/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 2, 76, 78, 75, 7, 67], ⟨567, true, (50141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [43, 37, 38, 79, 33, 72, 7], ⟨468, true, (14281/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [51, 0, 76, 78, 79, 13], ⟨126, true, (59861/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 67, 68, 70, 21, 87, 20], ⟨37, true, (411749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 68, 69, 71, 28, 37, 9], ⟨67, true, (102457/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [51, 69, 70, 72, 39, 20, 35], ⟨78, true, (7571/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 70, 71, 73, 20, 19, 18], ⟨237, true, (157407/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [53, 71, 72, 74, 83, 30, 4], ⟨267, true, (103041/1000000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (103041/1000000)⟩, ⟨237, true, (157407/500000)⟩, ⟨78, true, (7571/31250)⟩, ⟨67, true, (102457/500000)⟩, ⟨37, true, (411749/1000000)⟩, ⟨126, true, (59861/500000)⟩, ⟨468, true, (14281/100000)⟩, ⟨567, true, (50141/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 72, 73, 75, 10, 52, 78], ⟨367, true, (10791/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [50, 70, 71, 8, 38, 14, 89], ⟨17, true, (107593/1000000)⟩⟩, ⟨.polynomial 43, [42, 69], ⟨48, true, (115809/500000)⟩⟩, ⟨.polynomial 45, [15, 92, 86], ⟨25, true, (359837/1000000)⟩⟩, ⟨.polynomial 60, [95, 36, 14], ⟨34, true, (392681/1000000)⟩⟩, ⟨.polynomial 61, [70, 9, 94], ⟨357, false, (185873/500000)⟩⟩, ⟨.polynomial 62, [97, 19, 84], ⟨13, true, (175873/500000)⟩⟩, ⟨.polynomial 47, [96, 10, 14], ⟨56, true, (99549/250000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (99549/250000)⟩, ⟨13, true, (175873/500000)⟩, ⟨357, false, (185873/500000)⟩, ⟨34, true, (392681/1000000)⟩, ⟨25, true, (359837/1000000)⟩, ⟨48, true, (115809/500000)⟩, ⟨17, true, (107593/1000000)⟩, ⟨367, true, (10791/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [97, 10, 38], ⟨58, true, (448061/1000000)⟩⟩, ⟨.polynomial 48, [95, 93, 19], ⟨234, true, (18923/62500)⟩⟩, ⟨.polynomial 49, [96, 15, 88], ⟨123, true, (152861/500000)⟩⟩, ⟨.polynomial 50, [95, 93, 17], ⟨248, true, (32881/100000)⟩⟩, ⟨.polynomial 51, [43, 94, 21], ⟨258, true, (205543/500000)⟩⟩, ⟨.polynomial 52, [18, 95, 42], ⟨128, true, (189033/500000)⟩⟩, ⟨.polynomial 64, [86, 21, 22], ⟨156, true, (156787/500000)⟩⟩, ⟨.polynomial 53, [22, 85, 84], ⟨569, true, (143141/500000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (143141/500000)⟩, ⟨156, true, (156787/500000)⟩, ⟨128, true, (189033/500000)⟩, ⟨258, true, (205543/500000)⟩, ⟨248, true, (32881/100000)⟩, ⟨123, true, (152861/500000)⟩, ⟨234, true, (18923/62500)⟩, ⟨58, true, (448061/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨569, true, (143141/500000)⟩, ⟨156, true, (156787/500000)⟩, ⟨128, true, (189033/500000)⟩, ⟨258, true, (205543/500000)⟩, ⟨248, true, (32881/100000)⟩, ⟨123, true, (152861/500000)⟩, ⟨234, true, (18923/62500)⟩, ⟨58, true, (448061/1000000)⟩, ⟨56, true, (99549/250000)⟩, ⟨13, true, (175873/500000)⟩, ⟨357, false, (185873/500000)⟩, ⟨34, true, (392681/1000000)⟩, ⟨25, true, (359837/1000000)⟩, ⟨48, true, (115809/500000)⟩, ⟨17, true, (107593/1000000)⟩, ⟨367, true, (10791/100000)⟩, ⟨267, true, (103041/1000000)⟩, ⟨237, true, (157407/500000)⟩, ⟨78, true, (7571/31250)⟩, ⟨37, true, (411749/1000000)⟩, ⟨568, true, (38213/200000)⟩, ⟨56, false, (122423/200000)⟩, ⟨347, true, (183561/1000000)⟩, ⟨59, true, (114783/1000000)⟩, ⟨45, true, (160447/500000)⟩, ⟨137, true, (23099/125000)⟩, ⟨15, true, (15403/125000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 25, 27, 32, 33, 40, 49, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [9, 8, 69, 26, 43], ⟨16, true, (86437/500000)⟩⟩, ⟨.polynomial 54, [10, 8, 69, 27, 44], ⟨18, true, (43807/200000)⟩⟩, ⟨.polynomial 0, [72, 68, 11, 25, 42], ⟨15, true, (125321/1000000)⟩⟩, ⟨.polynomial 55, [66, 63, 65, 5, 38], ⟨126, true, (119857/1000000)⟩⟩, ⟨.polynomial 4, [15, 60, 73, 62, 46], ⟨346, true, (11697/100000)⟩⟩, ⟨.polynomial 56, [11, 59, 68, 64, 34], ⟨245, true, (198101/1000000)⟩⟩, ⟨.polynomial 68, [73, 9, 13, 67, 52], ⟨578, true, (57899/500000)⟩⟩, ⟨.polynomial 66, [26, 68, 74, 24, 17], ⟨27, true, (45441/250000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (45441/250000)⟩, ⟨578, true, (57899/500000)⟩, ⟨245, true, (198101/1000000)⟩, ⟨346, true, (11697/100000)⟩, ⟨126, true, (119857/1000000)⟩, ⟨15, true, (125321/1000000)⟩, ⟨18, true, (43807/200000)⟩, ⟨16, true, (86437/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [13, 75, 33, 20, 25, 5, 51], ⟨127, true, (30663/200000)⟩⟩, ⟨.polynomial 12, [67, 76, 60, 79, 31, 6, 48], ⟨137, true, (92917/500000)⟩⟩, ⟨.polynomial 59, [4, 75, 62, 82, 14, 18, 44], ⟨46, true, (188249/1000000)⟩⟩, ⟨.polynomial 14, [70, 83, 35, 75, 81, 73, 55], ⟨256, true, (127421/1000000)⟩⟩, ⟨.polynomial 22, [82, 63, 9, 34, 21, 65, 45], ⟨47, true, (137203/1000000)⟩⟩, ⟨.polynomial 24, [44, 12, 20, 69, 81, 14, 56], ⟨168, true, (21357/125000)⟩⟩, ⟨.polynomial 25, [66, 5, 17, 65, 18, 64, 50], ⟨178, true, (120389/1000000)⟩⟩, ⟨.polynomial 27, [7, 82, 76], ⟨25, true, (91941/250000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (91941/250000)⟩, ⟨178, true, (120389/1000000)⟩, ⟨168, true, (21357/125000)⟩, ⟨47, true, (137203/1000000)⟩, ⟨256, true, (127421/1000000)⟩, ⟨46, true, (188249/1000000)⟩, ⟨137, true, (92917/500000)⟩, ⟨127, true, (30663/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [85, 5, 11], ⟨34, true, (398219/1000000)⟩⟩, ⟨.polynomial 30, [86, 16, 73], ⟨13, true, (179437/500000)⟩⟩, ⟨.polynomial 31, [5, 85, 71], ⟨45, true, (323203/1000000)⟩⟩, ⟨.polynomial 67, [86, 37, 12], ⟨58, true, (45107/100000)⟩⟩, ⟨.polynomial 33, [84, 82, 15], ⟨234, true, (30297/100000)⟩⟩, ⟨.polynomial 34, [85, 9, 51], ⟨235, true, (7597/20000)⟩⟩, ⟨.polynomial 35, [86, 18, 78], ⟨123, true, (305857/1000000)⟩⟩, ⟨.polynomial 37, [84, 14, 73], ⟨125, true, (67863/200000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (67863/200000)⟩, ⟨123, true, (305857/1000000)⟩, ⟨235, true, (7597/20000)⟩, ⟨234, true, (30297/100000)⟩, ⟨58, true, (45107/100000)⟩, ⟨45, true, (323203/1000000)⟩, ⟨13, true, (179437/500000)⟩, ⟨34, true, (398219/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [12, 84, 44], ⟨258, true, (205743/500000)⟩⟩, ⟨.polynomial 39, [21, 85, 11], ⟨128, true, (383713/1000000)⟩⟩, ⟨.polynomial 40, [76, 19, 11], ⟨158, true, (329187/1000000)⟩⟩, ⟨.polynomial 41, [27, 48], ⟨59, true, (14373/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [74, 89, 95, 20, 11, 7, 87], ⟨347, true, (184721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 90, 96, 21, 99, 7], ⟨357, true, (4523/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 91, 97, 22, 43, 34, 82], ⟨478, true, (71733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 92, 98, 23, 11, 6], ⟨578, true, (116257/1000000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (116257/1000000)⟩, ⟨478, true, (71733/500000)⟩, ⟨357, true, (4523/31250)⟩, ⟨347, true, (184721/1000000)⟩, ⟨59, true, (14373/125000)⟩, ⟨158, true, (329187/1000000)⟩, ⟨128, true, (383713/1000000)⟩, ⟨258, true, (205743/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 62, 40, 101, 14, 29], ⟨16, true, (35267/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [76, 3, 100, 52, 107, 17], ⟨27, true, (182631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [76, 90, 1, 103, 77, 31], ⟨56, false, (30591/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [77, 91, 2, 104, 18, 93], ⟨346, true, (471/4000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 92, 3, 105, 16, 67, 9], ⟨568, true, (97759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 92, 102, 106, 51, 27, 22], ⟨167, true, (122521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 2, 100, 102, 99, 8, 91], ⟨567, true, (10029/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [67, 54, 55, 103, 43, 96, 8], ⟨468, true, (143109/1000000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (143109/1000000)⟩, ⟨567, true, (10029/100000)⟩, ⟨167, true, (122521/1000000)⟩, ⟨568, true, (97759/500000)⟩, ⟨346, true, (471/4000)⟩, ⟨56, false, (30591/50000)⟩, ⟨27, true, (182631/1000000)⟩, ⟨16, true, (35267/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨468, true, (143109/1000000)⟩, ⟨567, true, (10029/100000)⟩, ⟨167, true, (122521/1000000)⟩, ⟨568, true, (97759/500000)⟩, ⟨346, true, (471/4000)⟩, ⟨56, false, (30591/50000)⟩, ⟨27, true, (182631/1000000)⟩, ⟨16, true, (35267/200000)⟩, ⟨578, true, (116257/1000000)⟩, ⟨347, true, (184721/1000000)⟩, ⟨59, true, (14373/125000)⟩, ⟨128, true, (383713/1000000)⟩, ⟨125, true, (67863/200000)⟩, ⟨123, true, (305857/1000000)⟩, ⟨235, true, (7597/20000)⟩, ⟨234, true, (30297/100000)⟩, ⟨58, true, (45107/100000)⟩, ⟨45, true, (323203/1000000)⟩, ⟨13, true, (179437/500000)⟩, ⟨34, true, (398219/1000000)⟩, ⟨256, true, (127421/1000000)⟩, ⟨46, true, (188249/1000000)⟩, ⟨137, true, (92917/500000)⟩, ⟨15, true, (125321/1000000)⟩, ⟨18, true, (43807/200000)⟩, ⟨248, true, (32881/100000)⟩, ⟨56, true, (99549/250000)⟩, ⟨48, true, (115809/500000)⟩, ⟨569, false, (656177/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 37, 38, 44, 48, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [36, 0, 61, 63, 64, 11], ⟨126, true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 52, 53, 55, 20, 72, 19], ⟨37, true, (420777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 53, 54, 56, 23, 28, 9], ⟨67, true, (10749/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [36, 54, 55, 57, 30, 19, 27], ⟨78, true, (16217/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 55, 56, 58, 19, 18, 17], ⟨237, true, (79039/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [38, 56, 57, 59, 68, 25, 4], ⟨267, true, (103261/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 57, 58, 60, 10, 37, 63], ⟨367, true, (13509/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [35, 55, 56, 8, 30, 14, 74], ⟨17, true, (109391/1000000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (109391/1000000)⟩, ⟨367, true, (13509/125000)⟩, ⟨267, true, (103261/1000000)⟩, ⟨237, true, (79039/250000)⟩, ⟨78, true, (16217/62500)⟩, ⟨67, true, (10749/50000)⟩, ⟨37, true, (420777/1000000)⟩, ⟨126, true, (30163/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [33, 54], ⟨48, true, (14503/62500)⟩⟩, ⟨.polynomial 45, [15, 77, 71], ⟨25, true, (368631/1000000)⟩⟩, ⟨.polynomial 60, [80, 31, 14], ⟨34, true, (398999/1000000)⟩⟩, ⟨.polynomial 61, [55, 9, 79], ⟨357, false, (181359/500000)⟩⟩, ⟨.polynomial 62, [82, 19, 69], ⟨13, true, (72467/200000)⟩⟩, ⟨.polynomial 47, [81, 10, 14], ⟨56, true, (40827/100000)⟩⟩, ⟨.polynomial 63, [82, 10, 22], ⟨58, true, (468729/1000000)⟩⟩, ⟨.polynomial 48, [80, 78, 19], ⟨234, true, (243/800)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (243/800)⟩, ⟨58, true, (468729/1000000)⟩, ⟨56, true, (40827/100000)⟩, ⟨13, true, (72467/200000)⟩, ⟨357, false, (181359/500000)⟩, ⟨34, true, (398999/1000000)⟩, ⟨25, true, (368631/1000000)⟩, ⟨48, true, (14503/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [81, 15, 73], ⟨123, true, (76663/250000)⟩⟩, ⟨.polynomial 50, [80, 78, 17], ⟨248, true, (329109/1000000)⟩⟩, ⟨.polynomial 51, [38, 79, 21], ⟨258, true, (415939/1000000)⟩⟩, ⟨.polynomial 64, [70, 20, 21], ⟨156, true, (315811/1000000)⟩⟩, ⟨.polynomial 53, [21, 69, 68], ⟨569, true, (28629/100000)⟩⟩, ⟨.polynomial 65, [8, 7, 91, 44, 65], ⟨16, true, (22759/125000)⟩⟩, ⟨.polynomial 54, [9, 7, 91, 45, 66], ⟨18, true, (233659/1000000)⟩⟩, ⟨.polynomial 0, [94, 90, 10, 33, 64], ⟨15, true, (6343/50000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (6343/50000)⟩, ⟨18, true, (233659/1000000)⟩, ⟨16, true, (22759/125000)⟩, ⟨569, true, (28629/100000)⟩, ⟨156, true, (315811/1000000)⟩, ⟨258, true, (415939/1000000)⟩, ⟨248, true, (329109/1000000)⟩, ⟨123, true, (76663/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 4, [13, 81, 94, 83, 67], ⟨346, true, (5893/50000)⟩⟩, ⟨.polynomial 56, [9, 80, 89, 85, 55], ⟨245, true, (198481/1000000)⟩⟩, ⟨.polynomial 68, [94, 7, 11, 88, 73], ⟨578, true, (119237/1000000)⟩⟩, ⟨.polynomial 66, [25, 89, 95, 22, 15], ⟨27, true, (188947/1000000)⟩⟩, ⟨.polynomial 69, [40, 98, 8, 103, 48, 15, 72], ⟨126, true, (61093/500000)⟩⟩, ⟨.polynomial 58, [12, 97, 51, 19, 24, 5, 73], ⟨127, true, (156453/1000000)⟩⟩, ⟨.polynomial 12, [89, 98, 82, 101, 39, 6, 70], ⟨137, true, (186457/1000000)⟩⟩, ⟨.polynomial 59, [5, 97, 84, 104, 13, 17, 66], ⟨46, true, (192383/1000000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (192383/1000000)⟩, ⟨137, true, (186457/1000000)⟩, ⟨127, true, (156453/1000000)⟩, ⟨126, true, (61093/500000)⟩, ⟨27, true, (188947/1000000)⟩, ⟨578, true, (119237/1000000)⟩, ⟨245, true, (198481/1000000)⟩, ⟨346, true, (5893/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨46, true, (192383/1000000)⟩, ⟨137, true, (186457/1000000)⟩, ⟨127, true, (156453/1000000)⟩, ⟨126, true, (61093/500000)⟩, ⟨27, true, (188947/1000000)⟩, ⟨578, true, (119237/1000000)⟩, ⟨346, true, (5893/50000)⟩, ⟨15, true, (6343/50000)⟩, ⟨18, true, (233659/1000000)⟩, ⟨16, true, (22759/125000)⟩, ⟨569, true, (28629/100000)⟩, ⟨258, true, (415939/1000000)⟩, ⟨248, true, (329109/1000000)⟩, ⟨56, true, (40827/100000)⟩, ⟨13, true, (72467/200000)⟩, ⟨48, true, (14503/62500)⟩, ⟨17, true, (109391/1000000)⟩, ⟨367, true, (13509/125000)⟩, ⟨267, true, (103261/1000000)⟩, ⟨78, true, (16217/62500)⟩, ⟨37, true, (420777/1000000)⟩, ⟨568, true, (97759/500000)⟩, ⟨56, false, (30591/50000)⟩, ⟨347, true, (184721/1000000)⟩, ⟨45, true, (323203/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 18, 19, 23, 24, 25, 26, 28, 30, 35, 37, 41, 49, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [55, 68, 24, 60, 66, 58, 40], ⟨256, true, (127679/1000000)⟩⟩, ⟨.polynomial 22, [67, 48, 8, 24, 15, 50, 31], ⟨47, true, (138817/1000000)⟩⟩, ⟨.polynomial 25, [50, 4, 13, 49, 14, 48, 34], ⟨178, true, (60753/500000)⟩⟩, ⟨.polynomial 27, [7, 66, 60], ⟨25, true, (374947/1000000)⟩⟩, ⟨.polynomial 28, [69, 4, 10], ⟨34, true, (403243/1000000)⟩⟩, ⟨.polynomial 30, [70, 14, 57], ⟨13, true, (46009/125000)⟩⟩, ⟨.polynomial 31, [4, 69, 55], ⟨45, true, (324817/1000000)⟩⟩, ⟨.polynomial 67, [70, 26, 12], ⟨58, true, (471709/1000000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (471709/1000000)⟩, ⟨45, true, (324817/1000000)⟩, ⟨13, true, (46009/125000)⟩, ⟨34, true, (403243/1000000)⟩, ⟨25, true, (374947/1000000)⟩, ⟨178, true, (60753/500000)⟩, ⟨47, true, (138817/1000000)⟩, ⟨256, true, (127679/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [68, 66, 14], ⟨234, true, (15193/50000)⟩⟩, ⟨.polynomial 34, [69, 8, 36], ⟨235, true, (95027/250000)⟩⟩, ⟨.polynomial 35, [70, 13, 62], ⟨123, true, (154093/500000)⟩⟩, ⟨.polynomial 37, [68, 13, 57], ⟨125, true, (342453/1000000)⟩⟩, ⟨.polynomial 38, [11, 68, 33], ⟨258, true, (416197/1000000)⟩⟩, ⟨.polynomial 40, [59, 18, 10], ⟨158, true, (333743/1000000)⟩⟩, ⟨.polynomial 41, [24, 36], ⟨59, true, (11507/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [57, 72, 78, 19, 10, 6, 70], ⟨347, true, (92759/500000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (92759/500000)⟩, ⟨59, true, (11507/100000)⟩, ⟨158, true, (333743/1000000)⟩, ⟨258, true, (416197/1000000)⟩, ⟨125, true, (342453/1000000)⟩, ⟨123, true, (154093/500000)⟩, ⟨235, true, (95027/250000)⟩, ⟨234, true, (15193/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 73, 79, 20, 82, 6], ⟨357, true, (144771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 74, 80, 21, 32, 29, 65], ⟨478, true, (35891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 75, 81, 22, 10, 5], ⟨578, true, (59837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [58, 46, 32, 84, 13, 26], ⟨16, true, (184907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [59, 3, 83, 40, 90, 16], ⟨27, true, (189867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [59, 73, 1, 86, 60, 28], ⟨56, false, (611603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [60, 74, 2, 87, 17, 76], ⟨346, true, (59229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 75, 3, 88, 15, 51, 9], ⟨568, true, (49767/250000)⟩⟩]
def state35 : List Endpoint := [⟨568, true, (49767/250000)⟩, ⟨346, true, (59229/500000)⟩, ⟨56, false, (611603/1000000)⟩, ⟨27, true, (189867/1000000)⟩, ⟨16, true, (184907/1000000)⟩, ⟨578, true, (59837/500000)⟩, ⟨478, true, (35891/250000)⟩, ⟨357, true, (144771/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 75, 85, 89, 40, 25, 21], ⟨167, true, (24803/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 2, 83, 85, 82, 8, 74], ⟨567, true, (20059/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [51, 43, 44, 86, 38, 79, 8], ⟨468, true, (143241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 73, 74, 76, 22, 93, 21], ⟨37, true, (106941/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 74, 75, 77, 28, 41, 8], ⟨67, true, (111533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 75, 76, 78, 44, 21, 37], ⟨78, true, (67983/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 76, 77, 79, 21, 20, 19], ⟨237, true, (317179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [60, 77, 78, 80, 89, 30, 34], ⟨267, true, (103557/1000000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (103557/1000000)⟩, ⟨237, true, (317179/1000000)⟩, ⟨78, true, (67983/250000)⟩, ⟨67, true, (111533/500000)⟩, ⟨37, true, (106941/250000)⟩, ⟨468, true, (143241/1000000)⟩, ⟨567, true, (20059/200000)⟩, ⟨167, true, (24803/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨267, true, (103557/1000000)⟩, ⟨237, true, (317179/1000000)⟩, ⟨78, true, (67983/250000)⟩, ⟨67, true, (111533/500000)⟩, ⟨37, true, (106941/250000)⟩, ⟨468, true, (143241/1000000)⟩, ⟨567, true, (20059/200000)⟩, ⟨167, true, (24803/200000)⟩, ⟨568, true, (49767/250000)⟩, ⟨346, true, (59229/500000)⟩, ⟨56, false, (611603/1000000)⟩, ⟨27, true, (189867/1000000)⟩, ⟨16, true, (184907/1000000)⟩, ⟨578, true, (59837/500000)⟩, ⟨347, true, (92759/500000)⟩, ⟨59, true, (11507/100000)⟩, ⟨125, true, (342453/1000000)⟩, ⟨123, true, (154093/500000)⟩, ⟨45, true, (324817/1000000)⟩, ⟨256, true, (127679/1000000)⟩, ⟨46, true, (192383/1000000)⟩, ⟨137, true, (186457/1000000)⟩, ⟨15, true, (6343/50000)⟩, ⟨248, true, (329109/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 25, 31, 32, 33, 39, 44, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [28, 45, 46, 48, 9, 26, 51], ⟨367, true, (108189/1000000)⟩⟩, ⟨.polynomial 43, [24, 41], ⟨48, true, (232259/1000000)⟩⟩, ⟨.polynomial 45, [13, 64, 58], ⟨25, true, (375867/1000000)⟩⟩, ⟨.polynomial 60, [67, 23, 12], ⟨34, true, (403841/1000000)⟩⟩, ⟨.polynomial 61, [42, 8, 66], ⟨357, false, (355731/1000000)⟩⟩, ⟨.polynomial 62, [69, 17, 56], ⟨13, true, (370907/1000000)⟩⟩, ⟨.polynomial 47, [68, 9, 12], ⟨56, true, (416361/1000000)⟩⟩, ⟨.polynomial 47, [17, 69, 13], ⟨67, false, (104577/250000)⟩⟩]
def state37 : List Endpoint := [⟨67, false, (104577/250000)⟩, ⟨56, true, (416361/1000000)⟩, ⟨13, true, (370907/1000000)⟩, ⟨357, false, (355731/1000000)⟩, ⟨34, true, (403841/1000000)⟩, ⟨25, true, (375867/1000000)⟩, ⟨48, true, (232259/1000000)⟩, ⟨367, true, (108189/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 63, [70, 10, 21], ⟨58, true, (242303/500000)⟩⟩, ⟨.polynomial 48, [68, 66, 18], ⟨234, true, (152229/500000)⟩⟩, ⟨.polynomial 50, [67, 65, 15], ⟨248, true, (329241/1000000)⟩⟩, ⟨.polynomial 51, [30, 66, 19], ⟨258, true, (419747/1000000)⟩⟩, ⟨.polynomial 64, [57, 18, 19], ⟨156, true, (31731/100000)⟩⟩, ⟨.polynomial 53, [19, 56, 55], ⟨569, true, (57259/200000)⟩⟩, ⟨.polynomial 65, [8, 7, 78, 36, 52], ⟨16, true, (47413/250000)⟩⟩, ⟨.polynomial 54, [9, 6, 78, 37, 53], ⟨18, true, (61363/250000)⟩⟩]
def state38 : List Endpoint := [⟨18, true, (61363/250000)⟩, ⟨16, true, (47413/250000)⟩, ⟨569, true, (57259/200000)⟩, ⟨156, true, (31731/100000)⟩, ⟨258, true, (419747/1000000)⟩, ⟨248, true, (329241/1000000)⟩, ⟨234, true, (152229/500000)⟩, ⟨58, true, (242303/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [81, 77, 10, 31, 51], ⟨15, true, (5123/40000)⟩⟩, ⟨.polynomial 4, [13, 68, 81, 70, 54], ⟨346, true, (59271/500000)⟩⟩, ⟨.polynomial 56, [8, 67, 76, 72, 43], ⟨245, true, (39751/200000)⟩⟩, ⟨.polynomial 68, [81, 7, 10, 75, 60], ⟨578, true, (121891/1000000)⟩⟩, ⟨.polynomial 66, [24, 76, 82, 21, 15], ⟨27, true, (194753/1000000)⟩⟩, ⟨.polynomial 69, [37, 85, 8, 90, 40, 15, 59], ⟨126, true, (124033/1000000)⟩⟩, ⟨.polynomial 58, [39, 84, 43, 19, 23, 5, 60], ⟨127, true, (31801/200000)⟩⟩, ⟨.polynomial 12, [76, 85, 69, 88, 37, 6, 57], ⟨137, true, (18693/100000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (18693/100000)⟩, ⟨127, true, (31801/200000)⟩, ⟨126, true, (124033/1000000)⟩, ⟨27, true, (194753/1000000)⟩, ⟨578, true, (121891/1000000)⟩, ⟨245, true, (39751/200000)⟩, ⟨346, true, (59271/500000)⟩, ⟨15, true, (5123/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [5, 84, 71, 91, 13, 17, 54], ⟨46, true, (195651/1000000)⟩⟩, ⟨.polynomial 14, [79, 92, 43, 84, 90, 82, 64], ⟨256, true, (6393/50000)⟩⟩, ⟨.polynomial 22, [91, 72, 9, 40, 20, 74, 55], ⟨47, true, (140099/1000000)⟩⟩, ⟨.polynomial 25, [74, 4, 15, 73, 16, 72, 58], ⟨178, true, (122381/1000000)⟩⟩, ⟨.polynomial 27, [7, 90, 84], ⟨25, true, (380753/1000000)⟩⟩, ⟨.polynomial 28, [93, 4, 11], ⟨34, true, (407193/1000000)⟩⟩, ⟨.polynomial 30, [94, 15, 81], ⟨13, true, (93913/250000)⟩⟩, ⟨.polynomial 31, [4, 93, 79], ⟨45, true, (326099/1000000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (326099/1000000)⟩, ⟨13, true, (93913/250000)⟩, ⟨34, true, (407193/1000000)⟩, ⟨25, true, (380753/1000000)⟩, ⟨178, true, (122381/1000000)⟩, ⟨47, true, (140099/1000000)⟩, ⟨256, true, (6393/50000)⟩, ⟨46, true, (195651/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [94, 34, 12], ⟨58, true, (486823/1000000)⟩⟩, ⟨.polynomial 33, [92, 90, 15], ⟨234, true, (152271/500000)⟩⟩, ⟨.polynomial 34, [93, 8, 60], ⟨235, true, (380289/1000000)⟩⟩, ⟨.polynomial 35, [94, 13, 86], ⟨123, true, (310033/1000000)⟩⟩, ⟨.polynomial 37, [92, 13, 81], ⟨125, true, (69001/200000)⟩⟩, ⟨.polynomial 38, [11, 92, 45], ⟨258, true, (52491/125000)⟩⟩, ⟨.polynomial 40, [83, 18, 10], ⟨158, true, (42159/125000)⟩⟩, ⟨.polynomial 41, [25, 49], ⟨59, true, (28783/250000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (28783/250000)⟩, ⟨158, true, (42159/125000)⟩, ⟨258, true, (52491/125000)⟩, ⟨125, true, (69001/200000)⟩, ⟨123, true, (310033/1000000)⟩, ⟨235, true, (380289/1000000)⟩, ⟨234, true, (152271/500000)⟩, ⟨58, true, (486823/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨59, true, (28783/250000)⟩, ⟨158, true, (42159/125000)⟩, ⟨258, true, (52491/125000)⟩, ⟨125, true, (69001/200000)⟩, ⟨123, true, (310033/1000000)⟩, ⟨235, true, (380289/1000000)⟩, ⟨234, true, (152271/500000)⟩, ⟨58, true, (486823/1000000)⟩, ⟨45, true, (326099/1000000)⟩, ⟨13, true, (93913/250000)⟩, ⟨34, true, (407193/1000000)⟩, ⟨25, true, (380753/1000000)⟩, ⟨178, true, (122381/1000000)⟩, ⟨256, true, (6393/50000)⟩, ⟨46, true, (195651/1000000)⟩, ⟨137, true, (18693/100000)⟩, ⟨126, true, (124033/1000000)⟩, ⟨27, true, (194753/1000000)⟩, ⟨15, true, (5123/40000)⟩, ⟨18, true, (61363/250000)⟩, ⟨16, true, (47413/250000)⟩, ⟨248, true, (329241/1000000)⟩, ⟨67, false, (104577/250000)⟩, ⟨56, true, (416361/1000000)⟩, ⟨48, true, (232259/1000000)⟩, ⟨367, true, (108189/1000000)⟩, ⟨267, true, (103557/1000000)⟩, ⟨37, true, (106941/250000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 23, 24, 25, 29, 32, 33, 38, 39, 40, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 70, [20, 22], ⟨17, true, (56051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [46, 61, 67, 18, 11, 7, 59], ⟨347, true, (93071/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 62, 68, 19, 71, 7], ⟨357, true, (28959/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [48, 63, 69, 20, 27, 24, 54], ⟨478, true, (14361/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [49, 64, 70, 21, 11, 6], ⟨578, true, (61107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [47, 35, 28, 73, 14, 23], ⟨16, true, (38407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [48, 3, 72, 33, 79, 17], ⟨27, true, (19569/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [48, 62, 1, 75, 49, 25], ⟨56, false, (611431/1000000)⟩⟩]
def state42 : List Endpoint := [⟨56, false, (611431/1000000)⟩, ⟨27, true, (19569/100000)⟩, ⟨16, true, (38407/200000)⟩, ⟨578, true, (61107/500000)⟩, ⟨478, true, (14361/100000)⟩, ⟨357, true, (28959/200000)⟩, ⟨347, true, (93071/500000)⟩, ⟨17, true, (56051/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [49, 63, 2, 76, 18, 65], ⟨346, true, (23803/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [50, 64, 3, 77, 16, 40, 10], ⟨568, true, (40339/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 64, 74, 78, 9, 25, 22], ⟨167, true, (63029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 2, 72, 74, 71, 8, 63], ⟨567, true, (50149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [40, 37, 38, 75, 33, 68, 8], ⟨468, true, (71659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 62, 63, 65, 23, 82, 22], ⟨37, true, (433491/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 63, 64, 66, 28, 37, 8], ⟨67, true, (45943/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 64, 65, 67, 39, 22, 34], ⟨78, true, (276521/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (276521/1000000)⟩, ⟨67, true, (45943/200000)⟩, ⟨37, true, (433491/1000000)⟩, ⟨468, true, (71659/500000)⟩, ⟨567, true, (50149/500000)⟩, ⟨167, true, (63029/500000)⟩, ⟨568, true, (40339/200000)⟩, ⟨346, true, (23803/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 65, 66, 68, 22, 21, 20], ⟨237, true, (317971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [49, 66, 67, 69, 78, 30, 33], ⟨267, true, (25973/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [50, 67, 68, 70, 9, 48, 73], ⟨367, true, (108281/1000000)⟩⟩, ⟨.polynomial 43, [40, 63], ⟨48, true, (7261/31250)⟩⟩, ⟨.polynomial 45, [13, 86, 80], ⟨25, true, (38169/100000)⟩⟩, ⟨.polynomial 60, [89, 35, 12], ⟨34, true, (203833/500000)⟩⟩, ⟨.polynomial 61, [64, 8, 88], ⟨357, false, (87501/250000)⟩⟩, ⟨.polynomial 62, [91, 17, 78], ⟨13, true, (75607/200000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (75607/200000)⟩, ⟨357, false, (87501/250000)⟩, ⟨34, true, (203833/500000)⟩, ⟨25, true, (38169/100000)⟩, ⟨48, true, (7261/31250)⟩, ⟨367, true, (108281/1000000)⟩, ⟨267, true, (25973/250000)⟩, ⟨237, true, (317971/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [90, 9, 12], ⟨56, true, (423013/1000000)⟩⟩, ⟨.polynomial 47, [17, 91, 13], ⟨67, false, (418133/1000000)⟩⟩, ⟨.polynomial 63, [92, 10, 21], ⟨58, true, (98347/200000)⟩⟩, ⟨.polynomial 48, [90, 88, 18], ⟨234, true, (61003/200000)⟩⟩, ⟨.polynomial 50, [89, 87, 15], ⟨248, true, (164659/500000)⟩⟩, ⟨.polynomial 51, [42, 88, 19], ⟨258, true, (84511/200000)⟩⟩, ⟨.polynomial 64, [79, 18, 19], ⟨156, true, (79839/250000)⟩⟩, ⟨.polynomial 53, [19, 78, 77], ⟨569, true, (143149/500000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (143149/500000)⟩, ⟨156, true, (79839/250000)⟩, ⟨258, true, (84511/200000)⟩, ⟨248, true, (164659/500000)⟩, ⟨234, true, (61003/200000)⟩, ⟨58, true, (98347/200000)⟩, ⟨67, false, (418133/1000000)⟩, ⟨56, true, (423013/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨569, true, (143149/500000)⟩, ⟨156, true, (79839/250000)⟩, ⟨258, true, (84511/200000)⟩, ⟨248, true, (164659/500000)⟩, ⟨234, true, (61003/200000)⟩, ⟨58, true, (98347/200000)⟩, ⟨67, false, (418133/1000000)⟩, ⟨56, true, (423013/1000000)⟩, ⟨13, true, (75607/200000)⟩, ⟨357, false, (87501/250000)⟩, ⟨34, true, (203833/500000)⟩, ⟨25, true, (38169/100000)⟩, ⟨48, true, (7261/31250)⟩, ⟨367, true, (108281/1000000)⟩, ⟨267, true, (25973/250000)⟩, ⟨237, true, (317971/1000000)⟩, ⟨78, true, (276521/1000000)⟩, ⟨37, true, (433491/1000000)⟩, ⟨568, true, (40339/200000)⟩, ⟨56, false, (611431/1000000)⟩, ⟨347, true, (93071/500000)⟩, ⟨59, true, (28783/250000)⟩, ⟨125, true, (69001/200000)⟩, ⟨123, true, (310033/1000000)⟩, ⟨45, true, (326099/1000000)⟩, ⟨256, true, (6393/50000)⟩, ⟨137, true, (18693/100000)⟩, ⟨15, true, (5123/40000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 30, 32, 35, 36, 40, 45, 47, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [8, 7, 68, 27, 42], ⟨16, true, (49009/250000)⟩⟩, ⟨.polynomial 54, [9, 6, 68, 28, 43], ⟨18, true, (50571/200000)⟩⟩, ⟨.polynomial 0, [71, 67, 10, 23, 41], ⟨15, true, (129083/1000000)⟩⟩, ⟨.polynomial 4, [13, 58, 71, 60, 44], ⟨346, true, (119081/1000000)⟩⟩, ⟨.polynomial 56, [8, 57, 66, 62, 33], ⟨245, true, (198971/1000000)⟩⟩, ⟨.polynomial 68, [71, 7, 10, 65, 50], ⟨578, true, (12323/100000)⟩⟩, ⟨.polynomial 66, [23, 66, 72, 21, 15], ⟨27, true, (199671/1000000)⟩⟩, ⟨.polynomial 69, [29, 75, 8, 80, 32, 15, 49], ⟨126, true, (62819/500000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (62819/500000)⟩, ⟨27, true, (199671/1000000)⟩, ⟨578, true, (12323/100000)⟩, ⟨245, true, (198971/1000000)⟩, ⟨346, true, (119081/1000000)⟩, ⟨15, true, (129083/1000000)⟩, ⟨18, true, (50571/200000)⟩, ⟨16, true, (49009/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [31, 74, 34, 19, 23, 5, 50], ⟨127, true, (161127/1000000)⟩⟩, ⟨.polynomial 12, [66, 75, 59, 78, 29, 6, 47], ⟨137, true, (93659/500000)⟩⟩, ⟨.polynomial 59, [5, 74, 61, 81, 13, 17, 44], ⟨46, true, (198323/1000000)⟩⟩, ⟨.polynomial 14, [69, 82, 35, 74, 80, 72, 54], ⟨256, true, (128003/1000000)⟩⟩, ⟨.polynomial 22, [81, 62, 9, 32, 20, 64, 45], ⟨47, true, (141161/1000000)⟩⟩, ⟨.polynomial 25, [64, 4, 15, 63, 16, 62, 48], ⟨178, true, (7691/62500)⟩⟩, ⟨.polynomial 27, [7, 80, 74], ⟨25, true, (385671/1000000)⟩⟩, ⟨.polynomial 28, [83, 4, 11], ⟨34, true, (102601/250000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (102601/250000)⟩, ⟨25, true, (385671/1000000)⟩, ⟨178, true, (7691/62500)⟩, ⟨47, true, (141161/1000000)⟩, ⟨256, true, (128003/1000000)⟩, ⟨46, true, (198323/1000000)⟩, ⟨137, true, (93659/500000)⟩, ⟨127, true, (161127/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [84, 15, 71], ⟨13, true, (95509/250000)⟩⟩, ⟨.polynomial 31, [4, 83, 69], ⟨45, true, (327161/1000000)⟩⟩, ⟨.polynomial 67, [84, 34, 12], ⟨58, true, (492751/1000000)⟩⟩, ⟨.polynomial 33, [82, 80, 15], ⟨234, true, (305081/1000000)⟩⟩, ⟨.polynomial 34, [83, 8, 50], ⟨235, true, (23777/62500)⟩⟩, ⟨.polynomial 35, [84, 13, 76], ⟨123, true, (155819/500000)⟩⟩, ⟨.polynomial 37, [82, 13, 71], ⟨125, true, (347127/1000000)⟩⟩, ⟨.polynomial 38, [11, 82, 41], ⟨258, true, (211349/500000)⟩⟩]
def state48 : List Endpoint := [⟨258, true, (211349/500000)⟩, ⟨125, true, (347127/1000000)⟩, ⟨123, true, (155819/500000)⟩, ⟨235, true, (23777/62500)⟩, ⟨234, true, (305081/1000000)⟩, ⟨58, true, (492751/1000000)⟩, ⟨45, true, (327161/1000000)⟩, ⟨13, true, (95509/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 40, [73, 18, 10], ⟨158, true, (169643/500000)⟩⟩, ⟨.polynomial 41, [25, 44], ⟨59, true, (57591/500000)⟩⟩, ⟨.polynomial 70, [25, 32], ⟨17, true, (115909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [72, 87, 93, 20, 11, 7, 85], ⟨347, true, (186647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 88, 94, 21, 97, 7], ⟨357, true, (72407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 89, 95, 22, 41, 32, 80], ⟨478, true, (143633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [75, 90, 96, 23, 11, 6], ⟨578, true, (61693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [73, 61, 38, 99, 14, 28], ⟨16, true, (99037/500000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (99037/500000)⟩, ⟨578, true, (61693/500000)⟩, ⟨478, true, (143633/1000000)⟩, ⟨357, true, (72407/500000)⟩, ⟨347, true, (186647/1000000)⟩, ⟨17, true, (115909/1000000)⟩, ⟨59, true, (57591/500000)⟩, ⟨158, true, (169643/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨16, true, (99037/500000)⟩, ⟨578, true, (61693/500000)⟩, ⟨478, true, (143633/1000000)⟩, ⟨357, true, (72407/500000)⟩, ⟨347, true, (186647/1000000)⟩, ⟨17, true, (115909/1000000)⟩, ⟨59, true, (57591/500000)⟩, ⟨158, true, (169643/500000)⟩, ⟨125, true, (347127/1000000)⟩, ⟨123, true, (155819/500000)⟩, ⟨235, true, (23777/62500)⟩, ⟨234, true, (305081/1000000)⟩, ⟨58, true, (492751/1000000)⟩, ⟨45, true, (327161/1000000)⟩, ⟨13, true, (95509/250000)⟩, ⟨34, true, (102601/250000)⟩, ⟨25, true, (385671/1000000)⟩, ⟨178, true, (7691/62500)⟩, ⟨256, true, (128003/1000000)⟩, ⟨46, true, (198323/1000000)⟩, ⟨137, true, (93659/500000)⟩, ⟨126, true, (62819/500000)⟩, ⟨15, true, (129083/1000000)⟩, ⟨18, true, (50571/200000)⟩, ⟨248, true, (164659/500000)⟩, ⟨56, true, (423013/1000000)⟩, ⟨48, true, (7261/31250)⟩, ⟨367, true, (108281/1000000)⟩, ⟨267, true, (25973/250000)⟩, ⟨37, true, (433491/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 29, 30, 35, 39, 44, 45, 46, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [44, 3, 66, 29, 73, 16], ⟨27, true, (20061/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [44, 57, 1, 69, 45, 23], ⟨56, false, (611289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [45, 58, 2, 70, 17, 60], ⟨346, true, (119467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [46, 59, 3, 71, 15, 36, 10], ⟨568, true, (101407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 59, 68, 72, 9, 24, 21], ⟨167, true, (12879/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 2, 67, 68, 66, 8, 59], ⟨567, true, (100301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [36, 33, 34, 69, 30, 63, 8], ⟨468, true, (143371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 58, 59, 61, 22, 76, 21], ⟨37, true, (87659/200000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (87659/200000)⟩, ⟨468, true, (143371/1000000)⟩, ⟨567, true, (100301/1000000)⟩, ⟨167, true, (12879/100000)⟩, ⟨568, true, (101407/500000)⟩, ⟨346, true, (119467/1000000)⟩, ⟨56, false, (611289/1000000)⟩, ⟨27, true, (20061/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 59, 60, 62, 27, 33, 8], ⟨67, true, (235299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 60, 61, 63, 35, 21, 32], ⟨78, true, (278787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 61, 62, 64, 21, 20, 19], ⟨237, true, (318621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [45, 62, 63, 65, 73, 29, 32], ⟨267, true, (104181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 63, 64, 66, 9, 44, 68], ⟨367, true, (27089/250000)⟩⟩, ⟨.polynomial 43, [37, 59], ⟨48, true, (116203/500000)⟩⟩, ⟨.polynomial 45, [13, 80, 75], ⟨25, true, (38661/100000)⟩⟩, ⟨.polynomial 60, [83, 34, 12], ⟨34, true, (41079/100000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (41079/100000)⟩, ⟨25, true, (38661/100000)⟩, ⟨48, true, (116203/500000)⟩, ⟨367, true, (27089/250000)⟩, ⟨267, true, (104181/1000000)⟩, ⟨237, true, (318621/1000000)⟩, ⟨78, true, (278787/1000000)⟩, ⟨67, true, (235299/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [60, 8, 82], ⟨357, false, (863/2500)⟩⟩, ⟨.polynomial 62, [85, 17, 73], ⟨13, true, (192037/500000)⟩⟩, ⟨.polynomial 47, [84, 9, 12], ⟨56, true, (2143/5000)⟩⟩, ⟨.polynomial 47, [17, 85, 13], ⟨67, false, (104497/250000)⟩⟩, ⟨.polynomial 63, [86, 10, 21], ⟨58, true, (495173/1000000)⟩⟩, ⟨.polynomial 50, [83, 81, 14], ⟨248, true, (329371/1000000)⟩⟩, ⟨.polynomial 51, [40, 82, 18], ⟨258, true, (423817/1000000)⟩⟩, ⟨.polynomial 64, [74, 17, 18], ⟨156, true, (322091/1000000)⟩⟩]
def state52 : List Endpoint := [⟨156, true, (322091/1000000)⟩, ⟨258, true, (423817/1000000)⟩, ⟨248, true, (329371/1000000)⟩, ⟨58, true, (495173/1000000)⟩, ⟨67, false, (104497/250000)⟩, ⟨56, true, (2143/5000)⟩, ⟨13, true, (192037/500000)⟩, ⟨357, false, (863/2500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [18, 73, 72], ⟨569, true, (286301/1000000)⟩⟩, ⟨.polynomial 65, [7, 6, 93, 47, 69], ⟨16, true, (100753/500000)⟩⟩, ⟨.polynomial 54, [8, 5, 93, 48, 70], ⟨18, true, (25807/100000)⟩⟩, ⟨.polynomial 0, [96, 92, 9, 33, 68], ⟨15, true, (8121/62500)⟩⟩, ⟨.polynomial 4, [12, 84, 96, 86, 71], ⟨346, true, (59761/500000)⟩⟩, ⟨.polynomial 71, [14, 82, 42, 6, 68], ⟨245, true, (39843/200000)⟩⟩, ⟨.polynomial 68, [96, 7, 9, 91, 77], ⟨578, true, (123863/1000000)⟩⟩, ⟨.polynomial 66, [23, 92, 97, 20, 14], ⟨27, true, (2549/12500)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (2549/12500)⟩, ⟨578, true, (123863/1000000)⟩, ⟨245, true, (39843/200000)⟩, ⟨346, true, (59761/500000)⟩, ⟨15, true, (8121/62500)⟩, ⟨18, true, (25807/100000)⟩, ⟨16, true, (100753/500000)⟩, ⟨569, true, (286301/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨27, true, (2549/12500)⟩, ⟨578, true, (123863/1000000)⟩, ⟨245, true, (39843/200000)⟩, ⟨346, true, (59761/500000)⟩, ⟨15, true, (8121/62500)⟩, ⟨18, true, (25807/100000)⟩, ⟨16, true, (100753/500000)⟩, ⟨569, true, (286301/1000000)⟩, ⟨156, true, (322091/1000000)⟩, ⟨258, true, (423817/1000000)⟩, ⟨248, true, (329371/1000000)⟩, ⟨67, false, (104497/250000)⟩, ⟨56, true, (2143/5000)⟩, ⟨13, true, (192037/500000)⟩, ⟨25, true, (38661/100000)⟩, ⟨48, true, (116203/500000)⟩, ⟨367, true, (27089/250000)⟩, ⟨267, true, (104181/1000000)⟩, ⟨237, true, (318621/1000000)⟩, ⟨78, true, (278787/1000000)⟩, ⟨37, true, (87659/200000)⟩, ⟨568, true, (101407/500000)⟩, ⟨56, false, (611289/1000000)⟩, ⟨347, true, (186647/1000000)⟩, ⟨125, true, (347127/1000000)⟩, ⟨123, true, (155819/500000)⟩, ⟨45, true, (327161/1000000)⟩, ⟨256, true, (128003/1000000)⟩, ⟨137, true, (93659/500000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 28, 30, 36, 40, 41, 45, 50, 52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [24, 67, 8, 72, 27, 13, 43], ⟨126, true, (127097/1000000)⟩⟩, ⟨.polynomial 58, [26, 66, 29, 15, 19, 5, 44], ⟨127, true, (162923/1000000)⟩⟩, ⟨.polynomial 12, [59, 67, 53, 70, 25, 6, 41], ⟨137, true, (187643/1000000)⟩⟩, ⟨.polynomial 59, [5, 66, 55, 73, 13, 15, 38], ⟨46, true, (20057/100000)⟩⟩, ⟨.polynomial 14, [62, 74, 30, 66, 72, 65, 48], ⟨256, true, (64061/500000)⟩⟩, ⟨.polynomial 22, [73, 56, 9, 28, 18, 58, 39], ⟨47, true, (71029/500000)⟩⟩, ⟨.polynomial 25, [58, 4, 15, 57, 16, 56, 42], ⟨178, true, (4939/40000)⟩⟩, ⟨.polynomial 27, [7, 72, 67], ⟨25, true, (2437/6250)⟩⟩]
def state54 : List Endpoint := [⟨25, true, (2437/6250)⟩, ⟨178, true, (4939/40000)⟩, ⟨47, true, (71029/500000)⟩, ⟨256, true, (64061/500000)⟩, ⟨46, true, (20057/100000)⟩, ⟨137, true, (187643/1000000)⟩, ⟨127, true, (162923/1000000)⟩, ⟨126, true, (127097/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 28, [75, 4, 11], ⟨34, true, (103273/250000)⟩⟩, ⟨.polynomial 30, [76, 15, 64], ⟨13, true, (193753/500000)⟩⟩, ⟨.polynomial 31, [4, 75, 63], ⟨45, true, (164029/500000)⟩⟩, ⟨.polynomial 67, [76, 30, 12], ⟨58, true, (9913/20000)⟩⟩, ⟨.polynomial 33, [74, 73, 15], ⟨234, true, (152761/500000)⟩⟩, ⟨.polynomial 34, [75, 8, 44], ⟨235, true, (380551/1000000)⟩⟩, ⟨.polynomial 35, [76, 13, 69], ⟨123, true, (313097/1000000)⟩⟩, ⟨.polynomial 37, [75, 13, 65], ⟨125, true, (348923/1000000)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (348923/1000000)⟩, ⟨123, true, (313097/1000000)⟩, ⟨235, true, (380551/1000000)⟩, ⟨234, true, (152761/500000)⟩, ⟨58, true, (9913/20000)⟩, ⟨45, true, (164029/500000)⟩, ⟨13, true, (193753/500000)⟩, ⟨34, true, (103273/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [11, 75, 37], ⟨258, true, (6624/15625)⟩⟩, ⟨.polynomial 40, [67, 18, 10], ⟨158, true, (170169/500000)⟩⟩, ⟨.polynomial 41, [25, 40], ⟨59, true, (115223/1000000)⟩⟩, ⟨.polynomial 70, [25, 30], ⟨17, true, (29793/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [66, 80, 85, 20, 11, 7, 78], ⟨347, true, (187069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 81, 86, 21, 89, 7], ⟨357, true, (14483/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 82, 87, 22, 37, 32, 74], ⟨478, true, (4489/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 83, 88, 23, 11, 6], ⟨578, true, (15493/125000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (15493/125000)⟩, ⟨478, true, (4489/31250)⟩, ⟨357, true, (14483/100000)⟩, ⟨347, true, (187069/1000000)⟩, ⟨17, true, (29793/250000)⟩, ⟨59, true, (115223/1000000)⟩, ⟨158, true, (170169/500000)⟩, ⟨258, true, (6624/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 55, 36, 91, 14, 28], ⟨16, true, (101637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [68, 3, 90, 45, 97, 17], ⟨27, true, (204849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [68, 81, 1, 93, 69, 30], ⟨56, false, (611169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 82, 2, 94, 18, 84], ⟨346, true, (59923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 83, 3, 95, 16, 60, 10], ⟨568, true, (203371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 83, 92, 96, 9, 26, 22], ⟨167, true, (26221/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 2, 91, 92, 90, 8, 83], ⟨567, true, (100303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [60, 47, 48, 93, 41, 87, 8], ⟨468, true, (143413/1000000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (143413/1000000)⟩, ⟨567, true, (100303/1000000)⟩, ⟨167, true, (26221/200000)⟩, ⟨568, true, (203371/1000000)⟩, ⟨346, true, (59923/500000)⟩, ⟨56, false, (611169/1000000)⟩, ⟨27, true, (204849/1000000)⟩, ⟨16, true, (101637/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨468, true, (143413/1000000)⟩, ⟨567, true, (100303/1000000)⟩, ⟨167, true, (26221/200000)⟩, ⟨568, true, (203371/1000000)⟩, ⟨346, true, (59923/500000)⟩, ⟨56, false, (611169/1000000)⟩, ⟨27, true, (204849/1000000)⟩, ⟨16, true, (101637/500000)⟩, ⟨578, true, (15493/125000)⟩, ⟨347, true, (187069/1000000)⟩, ⟨59, true, (115223/1000000)⟩, ⟨125, true, (348923/1000000)⟩, ⟨123, true, (313097/1000000)⟩, ⟨235, true, (380551/1000000)⟩, ⟨234, true, (152761/500000)⟩, ⟨58, true, (9913/20000)⟩, ⟨45, true, (164029/500000)⟩, ⟨13, true, (193753/500000)⟩, ⟨34, true, (103273/250000)⟩, ⟨256, true, (64061/500000)⟩, ⟨46, true, (20057/100000)⟩, ⟨137, true, (187643/1000000)⟩, ⟨126, true, (127097/1000000)⟩, ⟨15, true, (8121/62500)⟩, ⟨18, true, (25807/100000)⟩, ⟨248, true, (329371/1000000)⟩, ⟨56, true, (2143/5000)⟩, ⟨48, true, (116203/500000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨28, false, (1197455277657/2200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 36, 37, 42, 44, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 47, 48, 50, 18, 64, 17], ⟨37, true, (442401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 48, 49, 51, 21, 27, 8], ⟨67, true, (29839/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [34, 49, 50, 52, 29, 17, 26], ⟨78, true, (56033/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [35, 50, 51, 53, 17, 16, 15], ⟨237, true, (319177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [36, 51, 52, 54, 61, 23, 26], ⟨267, true, (52221/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [37, 52, 53, 55, 9, 35, 56], ⟨367, true, (108419/1000000)⟩⟩, ⟨.polynomial 43, [31, 48], ⟨48, true, (58111/250000)⟩⟩, ⟨.polynomial 45, [13, 68, 63], ⟨25, true, (390849/1000000)⟩⟩]
def state58 : List Endpoint := [⟨25, true, (390849/1000000)⟩, ⟨48, true, (58111/250000)⟩, ⟨367, true, (108419/1000000)⟩, ⟨267, true, (52221/500000)⟩, ⟨237, true, (319177/1000000)⟩, ⟨78, true, (56033/200000)⟩, ⟨67, true, (29839/125000)⟩, ⟨37, true, (442401/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [71, 28, 12], ⟨34, true, (51677/125000)⟩⟩, ⟨.polynomial 61, [49, 8, 70], ⟨357, false, (170547/500000)⟩⟩, ⟨.polynomial 62, [73, 17, 61], ⟨13, true, (194637/500000)⟩⟩, ⟨.polynomial 47, [72, 9, 12], ⟨56, true, (86403/200000)⟩⟩, ⟨.polynomial 63, [73, 9, 20], ⟨58, true, (497109/1000000)⟩⟩, ⟨.polynomial 50, [70, 68, 13], ⟨248, true, (329413/1000000)⟩⟩, ⟨.polynomial 51, [33, 69, 17], ⟨258, true, (424493/1000000)⟩⟩, ⟨.polynomial 64, [62, 16, 17], ⟨156, true, (40551/125000)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (40551/125000)⟩, ⟨258, true, (424493/1000000)⟩, ⟨248, true, (329413/1000000)⟩, ⟨58, true, (497109/1000000)⟩, ⟨56, true, (86403/200000)⟩, ⟨13, true, (194637/500000)⟩, ⟨357, false, (170547/500000)⟩, ⟨34, true, (51677/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 53, [17, 61, 60], ⟨569, true, (286303/1000000)⟩⟩, ⟨.polynomial 65, [6, 5, 80, 40, 57], ⟨16, true, (25707/125000)⟩⟩, ⟨.polynomial 0, [82, 78, 7, 28, 56], ⟨15, true, (130671/1000000)⟩⟩, ⟨.polynomial 4, [10, 70, 82, 72, 58], ⟨346, true, (29973/250000)⟩⟩, ⟨.polynomial 71, [12, 69, 36, 5, 57], ⟨245, true, (200351/1000000)⟩⟩, ⟨.polynomial 68, [82, 6, 8, 77, 64], ⟨578, true, (24843/200000)⟩⟩, ⟨.polynomial 66, [21, 78, 83, 18, 12], ⟨27, true, (41529/200000)⟩⟩, ⟨.polynomial 69, [34, 86, 7, 91, 42, 12, 63], ⟨126, true, (25669/200000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (25669/200000)⟩, ⟨27, true, (41529/200000)⟩, ⟨578, true, (24843/200000)⟩, ⟨245, true, (200351/1000000)⟩, ⟨346, true, (29973/250000)⟩, ⟨15, true, (130671/1000000)⟩, ⟨16, true, (25707/125000)⟩, ⟨569, true, (286303/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [36, 85, 45, 16, 20, 5, 64], ⟨127, true, (164479/1000000)⟩⟩, ⟨.polynomial 59, [4, 84, 74, 91, 11, 13, 59], ⟨46, true, (202057/1000000)⟩⟩, ⟨.polynomial 14, [80, 92, 42, 84, 90, 83, 67], ⟨256, true, (128223/1000000)⟩⟩, ⟨.polynomial 22, [91, 75, 8, 36, 16, 77, 60], ⟨47, true, (142829/1000000)⟩⟩, ⟨.polynomial 25, [77, 3, 13, 76, 14, 75, 63], ⟨178, true, (61891/500000)⟩⟩, ⟨.polynomial 27, [6, 90, 85], ⟨25, true, (78729/200000)⟩⟩, ⟨.polynomial 28, [93, 4, 10], ⟨34, true, (414949/1000000)⟩⟩, ⟨.polynomial 30, [94, 13, 82], ⟨13, true, (48957/125000)⟩⟩]
def state61 : List Endpoint := [⟨13, true, (48957/125000)⟩, ⟨34, true, (414949/1000000)⟩, ⟨25, true, (78729/200000)⟩, ⟨178, true, (61891/500000)⟩, ⟨47, true, (142829/1000000)⟩, ⟨256, true, (128223/1000000)⟩, ⟨46, true, (202057/1000000)⟩, ⟨127, true, (164479/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨13, true, (48957/125000)⟩, ⟨34, true, (414949/1000000)⟩, ⟨25, true, (78729/200000)⟩, ⟨178, true, (61891/500000)⟩, ⟨47, true, (142829/1000000)⟩, ⟨256, true, (128223/1000000)⟩, ⟨46, true, (202057/1000000)⟩, ⟨126, true, (25669/200000)⟩, ⟨27, true, (41529/200000)⟩, ⟨578, true, (24843/200000)⟩, ⟨346, true, (29973/250000)⟩, ⟨15, true, (130671/1000000)⟩, ⟨569, true, (286303/1000000)⟩, ⟨248, true, (329413/1000000)⟩, ⟨56, true, (86403/200000)⟩, ⟨48, true, (58111/250000)⟩, ⟨367, true, (108419/1000000)⟩, ⟨267, true, (52221/500000)⟩, ⟨78, true, (56033/200000)⟩, ⟨37, true, (442401/1000000)⟩, ⟨56, false, (611169/1000000)⟩, ⟨237, false, (300739/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 18, 20, 25, 26, 27, 29, 31, 37, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 31, [4, 51, 40], ⟨45, true, (328829/1000000)⟩⟩, ⟨.polynomial 67, [52, 19, 10], ⟨58, true, (24869/50000)⟩⟩, ⟨.polynomial 33, [50, 49, 12], ⟨234, true, (76473/250000)⟩⟩, ⟨.polynomial 34, [51, 8, 26], ⟨235, true, (95163/250000)⟩⟩, ⟨.polynomial 35, [52, 11, 45], ⟨123, true, (62869/200000)⟩⟩, ⟨.polynomial 40, [42, 14, 8], ⟨158, true, (340997/1000000)⟩⟩, ⟨.polynomial 41, [18, 26], ⟨59, true, (115257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [40, 53, 58, 15, 61, 3], ⟨357, true, (36211/250000)⟩⟩]
def state62 : List Endpoint := [⟨357, true, (36211/250000)⟩, ⟨59, true, (115257/1000000)⟩, ⟨158, true, (340997/1000000)⟩, ⟨123, true, (62869/200000)⟩, ⟨235, true, (95163/250000)⟩, ⟨234, true, (76473/250000)⟩, ⟨58, true, (24869/50000)⟩, ⟨45, true, (328829/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [41, 54, 59, 16, 23, 21, 47], ⟨478, true, (71829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [40, 32, 23, 62, 9, 20], ⟨16, true, (51727/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [41, 2, 61, 29, 68, 12], ⟨27, true, (41711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [41, 52, 1, 64, 12, 54], ⟨346, true, (30027/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [42, 53, 2, 65, 10, 36, 6], ⟨568, true, (50927/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 1, 60, 61, 59, 5, 53], ⟨567, true, (20061/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [35, 30, 31, 62, 27, 56, 5], ⟨468, true, (143447/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 52, 53, 55, 16, 69, 15], ⟨37, true, (222743/500000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (222743/500000)⟩, ⟨468, true, (143447/1000000)⟩, ⟨567, true, (20061/200000)⟩, ⟨568, true, (50927/250000)⟩, ⟨346, true, (30027/250000)⟩, ⟨27, true, (41711/200000)⟩, ⟨16, true, (51727/250000)⟩, ⟨478, true, (71829/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 53, 54, 56, 22, 30, 6], ⟨67, true, (240873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 54, 55, 57, 14, 13, 12], ⟨237, true, (319647/1000000)⟩⟩, ⟨.polynomial 45, [7, 69, 64], ⟨25, true, (78911/200000)⟩⟩, ⟨.polynomial 60, [72, 25, 7], ⟨34, true, (83033/200000)⟩⟩, ⟨.polynomial 61, [51, 4, 71], ⟨357, false, (338009/1000000)⟩⟩, ⟨.polynomial 62, [74, 11, 62], ⟨13, true, (98227/250000)⟩⟩, ⟨.polynomial 47, [73, 5, 8], ⟨56, true, (217089/500000)⟩⟩, ⟨.polynomial 50, [70, 68, 8], ⟨248, true, (329447/1000000)⟩⟩]
def state64 : List Endpoint := [⟨248, true, (329447/1000000)⟩, ⟨56, true, (217089/500000)⟩, ⟨13, true, (98227/250000)⟩, ⟨357, false, (338009/1000000)⟩, ⟨34, true, (83033/200000)⟩, ⟨25, true, (78911/200000)⟩, ⟨237, true, (319647/1000000)⟩, ⟨67, true, (240873/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨248, true, (329447/1000000)⟩, ⟨56, true, (217089/500000)⟩, ⟨13, true, (98227/250000)⟩, ⟨357, false, (338009/1000000)⟩, ⟨34, true, (83033/200000)⟩, ⟨25, true, (78911/200000)⟩, ⟨237, true, (319647/1000000)⟩, ⟨37, true, (222743/500000)⟩, ⟨567, true, (20061/200000)⟩, ⟨568, true, (50927/250000)⟩, ⟨59, true, (115257/1000000)⟩, ⟨45, true, (328829/1000000)⟩, ⟨256, true, (128223/1000000)⟩, ⟨15, true, (130671/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 17, 23, 29, 35, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [12, 34, 9], ⟨258, true, (424931/1000000)⟩⟩, ⟨.polynomial 53, [9, 26, 25], ⟨569, true, (57261/200000)⟩⟩, ⟨.polynomial 65, [4, 3, 44, 15, 23], ⟨16, true, (104247/500000)⟩⟩, ⟨.polynomial 0, [46, 42, 5, 13, 22], ⟨15, true, (131187/1000000)⟩⟩, ⟨.polynomial 4, [8, 34, 46, 36, 24], ⟨346, true, (60069/500000)⟩⟩, ⟨.polynomial 71, [10, 33, 16, 4, 23], ⟨245, true, (100641/500000)⟩⟩, ⟨.polynomial 66, [13, 41, 46, 12, 9], ⟨27, true, (210519/1000000)⟩⟩, ⟨.polynomial 59, [1, 45, 35, 52, 7, 8, 23], ⟨46, true, (203027/1000000)⟩⟩]
def state65 : List Endpoint := [⟨46, true, (203027/1000000)⟩, ⟨27, true, (210519/1000000)⟩, ⟨245, true, (100641/500000)⟩, ⟨346, true, (60069/500000)⟩, ⟨15, true, (131187/1000000)⟩, ⟨16, true, (104247/500000)⟩, ⟨569, true, (57261/200000)⟩, ⟨258, true, (424931/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 14, [41, 53, 19, 45, 51, 44, 30], ⟨256, true, (128309/1000000)⟩⟩, ⟨.polynomial 28, [51, 1, 4], ⟨34, true, (83233/200000)⟩⟩, ⟨.polynomial 30, [52, 7, 40], ⟨13, true, (197247/500000)⟩⟩, ⟨.polynomial 33, [48, 47, 6], ⟨234, true, (153069/500000)⟩⟩, ⟨.polynomial 34, [49, 3, 27], ⟨235, true, (190369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [36, 48, 53, 6, 56, 0], ⟨357, true, (28971/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [35, 29, 15, 56, 3, 10], ⟨16, true, (41867/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 45, 0, 57, 5, 47], ⟨346, true, (120279/1000000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (120279/1000000)⟩, ⟨16, true, (41867/200000)⟩, ⟨357, true, (28971/200000)⟩, ⟨235, true, (190369/500000)⟩, ⟨234, true, (153069/500000)⟩, ⟨13, true, (197247/500000)⟩, ⟨34, true, (83233/200000)⟩, ⟨256, true, (128309/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨346, true, (120279/1000000)⟩, ⟨16, true, (41867/200000)⟩, ⟨357, true, (28971/200000)⟩, ⟨235, true, (190369/500000)⟩, ⟨234, true, (153069/500000)⟩, ⟨13, true, (197247/500000)⟩, ⟨569, true, (57261/200000)⟩, ⟨248, true, (329447/1000000)⟩, ⟨56, true, (217089/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, false, (41580/63001)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 14, 16, 17, 30, 33, 42, 43, 45, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [10, 0, 17, 18, 16, 2, 13], ⟨567, true, (50153/500000)⟩⟩]
def state67 : List Endpoint := [⟨567, true, (50153/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-197247/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-153069/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-190369/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-329447/1000000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-57261/200000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-41867/200000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-28971/200000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-50153/500000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-217089/500000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (197247/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((197247/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (153069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((153069/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (190369/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((190369/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (329447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((329447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (57261/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((57261/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (41867/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((41867/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (28971/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((28971/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (50153/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((50153/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (217089/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((217089/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((130523/1000000),(51801/125000)), ((12533/100000),(209263/500000)), ((293999/500000),(85493/100000)), ((275637/500000),(815759/1000000)), ((275637/500000),(85493/100000)), ((18427/31250),(872563/1000000)), ((375789/1000000),(626731/1000000)), ((31849/250000),(42029/125000)), ((382909/1000000),(711427/1000000)), ((81919/125000),(220/251)), ((781347/1000000),1), ((174693/1000000),(2263/5000)), ((12533/100000),(265637/500000)), ((757679/1000000),1)]

def box0 : Box := [((31/251),(426413/1000000)), ((31/251),(495757/1000000)), ((529671/1000000),(220/251)), ((799/1600),(425949/500000)), ((23343/55000),(220/251)), ((573587/1000000),(220/251)), ((243389/1000000),(161721/250000)), ((31/251),(458411/1000000)), ((55323/250000),(184509/250000)), ((54499/100000),(220/251)), ((702049/1000000),1), ((31/251),(801/1600)), ((31/251),(558181/1000000)), ((739777/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(426413/1000000)⟩, ⟨0,5,true,(573587/1000000)⟩, ⟨1,1,false,(527219/1000000)⟩, ⟨2,1,false,(495757/1000000)⟩, ⟨3,3,true,(799/1600)⟩, ⟨3,11,false,(801/1600)⟩, ⟨4,3,false,(425949/500000)⟩, ⟨5,13,true,(739777/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(426413/1000000)), ((31/251),(495757/1000000)), ((529671/1000000),(220/251)), ((799/1600),(425949/500000)), ((23343/55000),(220/251)), ((573587/1000000),(220/251)), ((147041/500000),(161721/250000)), ((31/251),(218217/500000)), ((299781/1000000),(7297/10000)), ((306217/500000),(220/251)), ((702049/1000000),1), ((31/251),(801/1600)), ((31/251),(549847/1000000)), ((739777/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(549847/1000000)⟩, ⟨7,6,true,(55601/200000)⟩, ⟨8,8,false,(18291/25000)⟩, ⟨9,8,false,(7297/10000)⟩, ⟨10,9,true,(306217/500000)⟩, ⟨11,6,true,(147041/500000)⟩, ⟨11,7,false,(218217/500000)⟩, ⟨12,8,true,(299781/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(426413/1000000)), ((123621/1000000),(114833/250000)), ((529671/1000000),(436161/500000)), ((799/1600),(425949/500000)), ((23343/55000),(436161/500000)), ((573587/1000000),(218951/250000)), ((71949/200000),(161721/250000)), ((31/251),(19071/50000)), ((299781/1000000),(7297/10000)), ((306217/500000),(220/251)), ((702049/1000000),1), ((31/251),(801/1600)), ((123621/1000000),(549847/1000000)), ((739777/1000000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(19071/50000)⟩, ⟨14,1,false,(114833/250000)⟩, ⟨14,6,true,(71949/200000)⟩, ⟨15,2,false,(436161/500000)⟩, ⟨16,4,false,(436161/500000)⟩, ⟨17,5,false,(218951/250000)⟩, ⟨18,12,true,(123621/1000000)⟩, ⟨19,1,true,(123621/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24843/200000),(42357/100000)), ((123737/1000000),(14201/31250)), ((285977/500000),(436161/500000)), ((66291/125000),(425949/500000)), ((799/1600),(436161/500000)), ((573587/1000000),(218951/250000)), ((71949/200000),(161721/250000)), ((31/251),(19071/50000)), ((299781/1000000),(7297/10000)), ((306217/500000),(220/251)), ((702049/1000000),1), ((168677/1000000),(801/1600)), ((123621/1000000),(549847/1000000)), ((739777/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(285977/500000)⟩, ⟨21,4,true,(799/1600)⟩, ⟨22,1,false,(14201/31250)⟩, ⟨22,3,true,(66291/125000)⟩, ⟨23,0,true,(24843/200000)⟩, ⟨24,1,true,(123737/1000000)⟩, ⟨25,11,true,(168677/1000000)⟩, ⟨0,0,false,(42357/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24843/200000),(42357/100000)), ((123737/1000000),(14201/31250)), ((285977/500000),(863881/1000000)), ((108929/200000),(829181/1000000)), ((799/1600),(436161/500000)), ((576449/1000000),(437883/500000)), ((71949/200000),(161721/250000)), ((31/251),(19071/50000)), ((299781/1000000),(7297/10000)), ((306217/500000),(220/251)), ((6127/8000),1), ((168677/1000000),(47593/100000)), ((123737/1000000),(549847/1000000)), ((739777/1000000),1)]
def cutGroup4 : List Cut := [⟨0,5,true,(576449/1000000)⟩, ⟨26,12,true,(123737/1000000)⟩, ⟨3,3,true,(108929/200000)⟩, ⟨3,11,false,(47593/100000)⟩, ⟨27,2,false,(863881/1000000)⟩, ⟨27,10,true,(6127/8000)⟩, ⟨4,3,false,(829181/1000000)⟩, ⟨5,5,false,(437883/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24843/200000),(42357/100000)), ((123737/1000000),(14201/31250)), ((285977/500000),(863881/1000000)), ((108929/200000),(829181/1000000)), ((799/1600),(436161/500000)), ((576449/1000000),(437883/500000)), ((71949/200000),(633743/1000000)), ((125651/1000000),(366207/1000000)), ((299781/1000000),(723901/1000000)), ((323213/500000),(220/251)), ((6127/8000),1), ((168677/1000000),(47593/100000)), ((123737/1000000),(544873/1000000)), ((37157/50000),1)]
def cutGroup5 : List Cut := [⟨5,13,true,(37157/50000)⟩, ⟨28,7,true,(125651/1000000)⟩, ⟨6,12,false,(544873/1000000)⟩, ⟨29,6,false,(633743/1000000)⟩, ⟨8,8,false,(29057/40000)⟩, ⟨9,8,false,(723901/1000000)⟩, ⟨10,9,true,(323213/500000)⟩, ⟨11,7,false,(366207/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125651/1000000),(42357/100000)), ((123737/1000000),(436139/1000000)), ((285977/500000),(859199/1000000)), ((108929/200000),(829181/1000000)), ((799/1600),(859199/1000000)), ((576449/1000000),(437883/500000)), ((368681/1000000),(633743/1000000)), ((125651/1000000),(363753/1000000)), ((354403/1000000),(723901/1000000)), ((323213/500000),(220/251)), ((6127/8000),1), ((168677/1000000),(47593/100000)), ((123737/1000000),(544873/1000000)), ((37157/50000),1)]
def cutGroup6 : List Cut := [⟨12,8,true,(354403/1000000)⟩, ⟨13,7,false,(363753/1000000)⟩, ⟨14,1,false,(436139/1000000)⟩, ⟨14,6,true,(368681/1000000)⟩, ⟨30,4,false,(863881/1000000)⟩, ⟨31,0,true,(125651/1000000)⟩, ⟨15,2,false,(859199/1000000)⟩, ⟨16,4,false,(859199/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130523/1000000),(42357/100000)), ((31087/250000),(21493/50000)), ((58089/100000),(859199/1000000)), ((108929/200000),(829181/1000000)), ((108929/200000),(859199/1000000)), ((576449/1000000),(873549/1000000)), ((368681/1000000),(633743/1000000)), ((125651/1000000),(363753/1000000)), ((354403/1000000),(723901/1000000)), ((323213/500000),(220/251)), ((6127/8000),1), ((168677/1000000),(47593/100000)), ((31087/250000),(544873/1000000)), ((37157/50000),1)]
def cutGroup7 : List Cut := [⟨17,5,false,(873549/1000000)⟩, ⟨18,12,true,(31087/250000)⟩, ⟨19,1,true,(31087/250000)⟩, ⟨20,2,true,(58089/100000)⟩, ⟨21,4,true,(108929/200000)⟩, ⟨22,1,false,(21493/50000)⟩, ⟨23,0,true,(31639/250000)⟩, ⟨32,0,true,(130523/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130523/1000000),(51801/125000)), ((125163/1000000),(21493/50000)), ((58089/100000),(171581/200000)), ((275637/500000),(829181/1000000)), ((108929/200000),(859199/1000000)), ((18427/31250),(873549/1000000)), ((368681/1000000),(633743/1000000)), ((125651/1000000),(363753/1000000)), ((354403/1000000),(723901/1000000)), ((323213/500000),(220/251)), ((6127/8000),1), ((174693/1000000),(2263/5000)), ((125163/1000000),(544873/1000000)), ((37157/50000),1)]
def cutGroup8 : List Cut := [⟨24,1,true,(125163/1000000)⟩, ⟨25,11,true,(174693/1000000)⟩, ⟨0,0,false,(51801/125000)⟩, ⟨0,5,true,(18427/31250)⟩, ⟨26,12,true,(125163/1000000)⟩, ⟨3,3,true,(275637/500000)⟩, ⟨3,11,false,(2263/5000)⟩, ⟨27,2,false,(171581/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130523/1000000),(51801/125000)), ((125163/1000000),(21493/50000)), ((58089/100000),(171581/200000)), ((275637/500000),(815759/1000000)), ((108929/200000),(859199/1000000)), ((18427/31250),(109163/125000)), ((368681/1000000),(626731/1000000)), ((3173/25000),(363753/1000000)), ((354403/1000000),(142837/200000)), ((323213/500000),(220/251)), ((781347/1000000),1), ((174693/1000000),(2263/5000)), ((125163/1000000),(265637/500000)), ((757679/1000000),1)]
def cutGroup9 : List Cut := [⟨27,10,true,(781347/1000000)⟩, ⟨4,3,false,(815759/1000000)⟩, ⟨5,5,false,(109163/125000)⟩, ⟨5,13,true,(757679/1000000)⟩, ⟨28,7,true,(3173/25000)⟩, ⟨6,12,false,(265637/500000)⟩, ⟨29,6,false,(626731/1000000)⟩, ⟨8,8,false,(142837/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130523/1000000),(51801/125000)), ((125163/1000000),(422547/1000000)), ((58089/100000),(171581/200000)), ((275637/500000),(815759/1000000)), ((108929/200000),(171581/200000)), ((18427/31250),(109163/125000)), ((375789/1000000),(626731/1000000)), ((31849/250000),(42029/125000)), ((382909/1000000),(711427/1000000)), ((81919/125000),(220/251)), ((781347/1000000),1), ((174693/1000000),(2263/5000)), ((125163/1000000),(265637/500000)), ((757679/1000000),1)]
def cutGroup10 : List Cut := [⟨9,8,false,(711427/1000000)⟩, ⟨10,9,true,(81919/125000)⟩, ⟨11,7,false,(42029/125000)⟩, ⟨12,8,true,(382909/1000000)⟩, ⟨33,7,true,(31849/250000)⟩, ⟨14,1,false,(422547/1000000)⟩, ⟨14,6,true,(375789/1000000)⟩, ⟨30,4,false,(171581/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨15,2,false,(85493/100000)⟩, ⟨16,4,false,(85493/100000)⟩, ⟨17,5,false,(872563/1000000)⟩, ⟨18,12,true,(12533/100000)⟩, ⟨19,1,true,(12533/100000)⟩, ⟨20,2,true,(293999/500000)⟩, ⟨21,4,true,(275637/500000)⟩, ⟨22,1,false,(209263/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-37544392873/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((47595402461/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((44587937877/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-63195241409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-314629007/1953125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-95102831217/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14626270601/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-410970607/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-22937179691/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-177840364437/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-15176828117/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((62056856897/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((56403387633/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((15833366787/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,9) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (4431567627/10000000000)⟩, ⟨369, false, (13684641257/31250000000)⟩, ⟨139, false, (5188138347/7812500000)⟩, ⟨135, false, (85493/100000)⟩, ⟨128, false, (81992903721/100000000000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨125, false, (199828995863/250000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨235, false, (456/625)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (169318017093/1000000000000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (14626270601/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨245, true, (56368377341/250000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (404009955909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨14, true, (21907/125000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (188961873249/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (115755249977/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (4431567627/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((4431567627/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (13684641257/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((13684641257/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (5188138347/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((5188138347/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (85493/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((85493/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (81992903721/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((81992903721/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (100032570601/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((100032570601/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (199828995863/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((199828995863/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (28036059911/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((28036059911/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (39991134209/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((39991134209/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (49736091/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((49736091/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (456/625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((456/625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (46498263/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((46498263/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (42256361371/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((42256361371/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1585980643/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1585980643/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (318763956613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((318763956613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (101585680989/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((101585680989/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (2794121791/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((2794121791/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1585980643/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1585980643/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (85493/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((85493/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (75753501043/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((75753501043/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (13449760781/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((13449760781/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (18730478401/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((18730478401/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (291191914313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((291191914313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (138988499097/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-138988499097/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (169318017093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-169318017093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (5568432373/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-5568432373/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (14507/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-14507/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (14626270601/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-14626270601/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (28679839343/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-28679839343/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (56368377341/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-56368377341/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (404009955909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-404009955909/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (21907/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-21907/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (188961873249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-188961873249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (115755249977/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-115755249977/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (8,4,5,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,5,4,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,2,8)]), (1,[(0,8,5)]), (-1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,5,8)
def clause : Clause := [[(-1,[25]), (1,[58]), (1,[28]), (-1,[258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [[(-1,[25, 268]), (1,[26, 258]), (-1,[28, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,2,4,6⟩
def clause : Clause := [[(-1,[25, 456]), (-1,[45, 256]), (1,[56, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,0,1,6,9⟩
def clause : Clause := [[(-1,[15, 569]), (-1,[56, 159]), (1,[59, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(1,[14, 367]), (-1,[147, 36]), (-1,[17, 346]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    signed_clause hs C63.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 3) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 8) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 8) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 8) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,8,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,8,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 8) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    signed_clause hs C91.terms (by
      have h := p.upper_area.2
      norm_num [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 51, 42], ⟨25, true, (60351/200000)⟩⟩, ⟨.polynomial 0, [22, 52, 43], ⟨27, false, (6459/15625)⟩⟩, ⟨.polynomial 1, [44, 43, 30], ⟨125, true, (21001/50000)⟩⟩, ⟨.polynomial 2, [66, 46, 63, 48, 7], ⟨24, true, (9073/40000)⟩⟩, ⟨.polynomial 2, [67, 47, 64, 49, 26], ⟨128, true, (319343/1000000)⟩⟩, ⟨.polynomial 3, [50, 45, 49, 0, 12], ⟨126, true, (148101/1000000)⟩⟩, ⟨.polynomial 4, [64, 42, 61, 45, 25], ⟨358, true, (138629/1000000)⟩⟩, ⟨.polynomial 5, [66, 41, 63, 45, 24], ⟨346, true, (68517/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (68517/500000)⟩, ⟨358, true, (138629/1000000)⟩, ⟨126, true, (148101/1000000)⟩, ⟨128, true, (319343/1000000)⟩, ⟨24, true, (9073/40000)⟩, ⟨125, true, (21001/50000)⟩, ⟨27, false, (6459/15625)⟩, ⟨25, true, (60351/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [65, 44, 63, 46, 27], ⟨138, true, (239337/1000000)⟩⟩, ⟨.polynomial 7, [67, 43, 65, 44, 26], ⟨356, true, (183239/1000000)⟩⟩, ⟨.polynomial 8, [67, 37, 59, 45, 12], ⟨15, true, (116929/1000000)⟩⟩, ⟨.polynomial 9, [71, 41, 61, 54, 16], ⟨48, true, (6931/40000)⟩⟩, ⟨.polynomial 10, [58, 67, 42, 76, 55, 70, 31], ⟨258, true, (350059/1000000)⟩⟩, ⟨.polynomial 11, [70, 57, 47, 9, 69, 58, 24], ⟨16, true, (33733/200000)⟩⟩, ⟨.polynomial 12, [48, 57, 47, 59, 5, 58, 25], ⟨168, true, (170621/1000000)⟩⟩, ⟨.polynomial 13, [54, 77, 69, 62, 73, 59, 34], ⟨256, true, (137261/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (137261/1000000)⟩, ⟨168, true, (170621/1000000)⟩, ⟨16, true, (33733/200000)⟩, ⟨258, true, (350059/1000000)⟩, ⟨48, true, (6931/40000)⟩, ⟨15, true, (116929/1000000)⟩, ⟨356, true, (183239/1000000)⟩, ⟨138, true, (239337/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [12, 6, 60, 74, 78, 55, 26], ⟨46, true, (2049/12500)⟩⟩, ⟨.polynomial 15, [62, 7, 11, 56, 61, 52, 27], ⟨146, true, (61093/250000)⟩⟩, ⟨.polynomial 16, [62, 9, 58, 56, 61, 52, 27], ⟨468, true, (78533/500000)⟩⟩, ⟨.polynomial 17, [18, 48, 61, 72, 70, 64, 19], ⟨27, true, (110239/500000)⟩⟩, ⟨.polynomial 18, [72, 49, 46, 73, 71, 2, 20], ⟨67, true, (36653/250000)⟩⟩, ⟨.polynomial 19, [79, 50, 10, 58, 78, 52, 24], ⟨47, true, (129001/1000000)⟩⟩, ⟨.polynomial 20, [65, 73, 10, 64, 82, 53, 44], ⟨578, true, (14597/125000)⟩⟩, ⟨.polynomial 21, [53, 64, 10, 52, 66, 51, 31], ⟨178, true, (31361/250000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (31361/250000)⟩, ⟨578, true, (14597/125000)⟩, ⟨47, true, (129001/1000000)⟩, ⟨67, true, (36653/250000)⟩, ⟨27, true, (110239/500000)⟩, ⟨468, true, (78533/500000)⟩, ⟨146, true, (61093/250000)⟩, ⟨46, true, (2049/12500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [63, 72, 78, 57, 82, 5, 43], ⟨568, true, (97977/500000)⟩⟩, ⟨.polynomial 23, [5, 76, 67], ⟨25, true, (203239/500000)⟩⟩, ⟨.polynomial 24, [82, 9, 18], ⟨34, true, (196977/500000)⟩⟩, ⟨.polynomial 25, [45, 83, 17], ⟨56, false, (578691/1000000)⟩⟩, ⟨.polynomial 26, [84, 14, 62], ⟨13, true, (70933/200000)⟩⟩, ⟨.polynomial 27, [7, 80, 60], ⟨45, true, (315001/1000000)⟩⟩, ⟨.polynomial 28, [81, 9, 56], ⟨56, true, (83153/250000)⟩⟩, ⟨.polynomial 29, [78, 75, 23], ⟨234, true, (161517/500000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (161517/500000)⟩, ⟨56, true, (83153/250000)⟩, ⟨45, true, (315001/1000000)⟩, ⟨13, true, (70933/200000)⟩, ⟨56, false, (578691/1000000)⟩, ⟨34, true, (196977/500000)⟩, ⟨25, true, (203239/500000)⟩, ⟨568, true, (97977/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [79, 16, 22], ⟨235, true, (827/2000)⟩⟩, ⟨.polynomial 31, [80, 27, 67], ⟨123, true, (334101/1000000)⟩⟩, ⟨.polynomial 32, [78, 74, 15], ⟨248, true, (171533/500000)⟩⟩, ⟨.polynomial 33, [19, 75, 10], ⟨258, true, (85243/200000)⟩⟩, ⟨.polynomial 34, [30, 76, 21], ⟨128, true, (205861/500000)⟩⟩, ⟨.polynomial 35, [65, 14, 13], ⟨158, true, (16761/50000)⟩⟩, ⟨.polynomial 36, [3, 58], ⟨48, true, (49683/250000)⟩⟩, ⟨.polynomial 37, [10, 55], ⟨18, true, (199673/1000000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (199673/1000000)⟩, ⟨48, true, (49683/250000)⟩, ⟨158, true, (16761/50000)⟩, ⟨128, true, (205861/500000)⟩, ⟨258, true, (85243/200000)⟩, ⟨248, true, (171533/500000)⟩, ⟨123, true, (334101/1000000)⟩, ⟨235, true, (827/2000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [65, 12], ⟨59, true, (4847/40000)⟩⟩, ⟨.polynomial 39, [66, 42], ⟨359, true, (15957/100000)⟩⟩, ⟨.polynomial 40, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [64, 85, 94, 23, 107, 61], ⟨37, false, (143799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 86, 95, 24, 102, 11], ⟨357, true, (171841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 87, 96, 25, 95, 9], ⟨578, true, (64409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [64, 36, 15, 102, 61, 4], ⟨369, false, (390747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 81, 33, 103, 20, 85], ⟨346, true, (17423/125000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (17423/125000)⟩, ⟨369, false, (390747/1000000)⟩, ⟨578, true, (64409/500000)⟩, ⟨357, true, (171841/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (15957/100000)⟩, ⟨59, true, (4847/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨346, true, (17423/125000)⟩, ⟨369, false, (390747/1000000)⟩, ⟨578, true, (64409/500000)⟩, ⟨357, true, (171841/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (4847/40000)⟩, ⟨18, true, (199673/1000000)⟩, ⟨48, true, (49683/250000)⟩, ⟨158, true, (16761/50000)⟩, ⟨128, true, (205861/500000)⟩, ⟨258, true, (85243/200000)⟩, ⟨248, true, (171533/500000)⟩, ⟨123, true, (334101/1000000)⟩, ⟨235, true, (827/2000)⟩, ⟨234, true, (161517/500000)⟩, ⟨45, true, (315001/1000000)⟩, ⟨13, true, (70933/200000)⟩, ⟨34, true, (196977/500000)⟩, ⟨25, true, (203239/500000)⟩, ⟨178, true, (31361/250000)⟩, ⟨468, true, (78533/500000)⟩, ⟨46, true, (2049/12500)⟩, ⟨256, true, (137261/1000000)⟩, ⟨168, true, (170621/1000000)⟩, ⟨16, true, (33733/200000)⟩, ⟨356, true, (183239/1000000)⟩, ⟨358, true, (138629/1000000)⟩, ⟨126, true, (148101/1000000)⟩, ⟨125, true, (21001/50000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨125, false, (199828995863/250000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (14626270601/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (404009955909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 29, 31, 32, 33, 34, 38, 41, 42, 45, 46, 48, 51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 103, 104, 106, 108] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 0, 67, 69, 19, 76, 16], ⟨56, true, (98911/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 1, 68, 70, 30, 61, 58], ⟨156, true, (3553/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 2, 69, 71, 68, 5, 58], ⟨567, true, (105319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [40, 62, 31, 72, 14, 30, 12], ⟨568, true, (209359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [39, 25, 68, 71, 72, 14], ⟨126, true, (81711/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,8, false⟩, [40, 26, 69, 72, 38, 60], ⟨568, false, (519377/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 59, 71, 72, 21, 69, 68], ⟨347, true, (42737/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [40, 3, 71, 30, 26, 84], ⟨26, true, (95091/1000000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (95091/1000000)⟩, ⟨347, true, (42737/200000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨126, true, (81711/500000)⟩, ⟨568, true, (209359/1000000)⟩, ⟨567, true, (105319/1000000)⟩, ⟨156, true, (3553/10000)⟩, ⟨56, true, (98911/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 61, 62, 64, 26, 84, 25], ⟨37, true, (217061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 62, 63, 65, 31, 8, 34], ⟨67, true, (26693/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 63, 64, 66, 18, 82, 17], ⟨78, true, (30251/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 64, 65, 67, 26, 25, 24], ⟨237, true, (344341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 65, 66, 68, 12, 38, 71], ⟨367, true, (121671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 66, 67, 69, 34, 9, 37], ⟨678, true, (42721/250000)⟩⟩, ⟨.polynomial 41, [26, 61], ⟨48, true, (65809/250000)⟩⟩, ⟨.polynomial 42, [7, 85, 79], ⟨28, true, (281091/1000000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (281091/1000000)⟩, ⟨48, true, (65809/250000)⟩, ⟨678, true, (42721/250000)⟩, ⟨367, true, (121671/1000000)⟩, ⟨237, true, (344341/1000000)⟩, ⟨78, true, (30251/125000)⟩, ⟨67, true, (26693/125000)⟩, ⟨37, true, (217061/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [91, 38, 16], ⟨34, true, (24769/62500)⟩⟩, ⟨.polynomial 44, [62, 92, 16], ⟨356, false, (183143/500000)⟩⟩, ⟨.polynomial 45, [9, 91, 21], ⟨35, true, (698963/1000000)⟩⟩, ⟨.polynomial 46, [92, 9, 16], ⟨56, true, (411863/1000000)⟩⟩, ⟨.polynomial 47, [93, 9, 22], ⟨58, true, (231913/500000)⟩⟩, ⟨.polynomial 48, [90, 88, 21], ⟨234, true, (40673/125000)⟩⟩, ⟨.polynomial 49, [45, 86, 18], ⟨258, true, (21981/50000)⟩⟩, ⟨.polynomial 50, [18, 87, 47], ⟨128, true, (427043/1000000)⟩⟩]
def state8 : List Endpoint := [⟨128, true, (427043/1000000)⟩, ⟨258, true, (21981/50000)⟩, ⟨234, true, (40673/125000)⟩, ⟨58, true, (231913/500000)⟩, ⟨56, true, (411863/1000000)⟩, ⟨35, true, (698963/1000000)⟩, ⟨356, false, (183143/500000)⟩, ⟨34, true, (24769/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [77, 26, 44], ⟨158, true, (173631/500000)⟩⟩, ⟨.polynomial 52, [22, 76, 75], ⟨569, true, (291319/1000000)⟩⟩, ⟨.polynomial 53, [7, 97, 43, 32, 68], ⟨15, true, (33217/250000)⟩⟩, ⟨.polynomial 3, [95, 91, 94, 3, 62], ⟨126, true, (165963/1000000)⟩⟩, ⟨.polynomial 4, [9, 89, 102, 91, 74], ⟨358, true, (69619/500000)⟩⟩, ⟨.polynomial 5, [12, 88, 104, 91, 73], ⟨346, true, (8733/62500)⟩⟩, ⟨.polynomial 6, [47, 91, 104, 92, 76], ⟨138, true, (124313/500000)⟩⟩, ⟨.polynomial 7, [12, 90, 106, 91, 75], ⟨356, true, (183967/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (183967/1000000)⟩, ⟨138, true, (124313/500000)⟩, ⟨346, true, (8733/62500)⟩, ⟨358, true, (69619/500000)⟩, ⟨126, true, (165963/1000000)⟩, ⟨15, true, (33217/250000)⟩, ⟨569, true, (291319/1000000)⟩, ⟨158, true, (173631/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, true, (183967/1000000)⟩, ⟨138, true, (124313/500000)⟩, ⟨346, true, (8733/62500)⟩, ⟨358, true, (69619/500000)⟩, ⟨126, true, (165963/1000000)⟩, ⟨15, true, (33217/250000)⟩, ⟨569, true, (291319/1000000)⟩, ⟨158, true, (173631/500000)⟩, ⟨258, true, (21981/50000)⟩, ⟨234, true, (40673/125000)⟩, ⟨58, true, (231913/500000)⟩, ⟨56, true, (411863/1000000)⟩, ⟨35, true, (698963/1000000)⟩, ⟨356, false, (183143/500000)⟩, ⟨28, true, (281091/1000000)⟩, ⟨48, true, (65809/250000)⟩, ⟨678, true, (42721/250000)⟩, ⟨367, true, (121671/1000000)⟩, ⟨237, true, (344341/1000000)⟩, ⟨67, true, (26693/125000)⟩, ⟨37, true, (217061/500000)⟩, ⟨347, true, (42737/200000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨156, true, (3553/10000)⟩, ⟨369, false, (390747/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨248, true, (171533/500000)⟩, ⟨45, true, (315001/1000000)⟩, ⟨13, true, (70933/200000)⟩, ⟨25, true, (203239/500000)⟩, ⟨256, true, (137261/1000000)⟩, ⟨125, true, (21001/50000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (14626270601/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 30, 33, 36, 37, 44, 48, 49, 51, 55, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [9, 59, 70, 65, 26], ⟨245, true, (120661/500000)⟩⟩, ⟨.polynomial 55, [30, 60, 6, 65, 36], ⟨14, true, (202283/1000000)⟩⟩, ⟨.polynomial 56, [13, 68, 74, 33, 24], ⟨26, true, (49163/500000)⟩⟩, ⟨.polynomial 57, [79, 26, 14, 64, 16], ⟨16, true, (97391/500000)⟩⟩, ⟨.polynomial 58, [24, 72, 78, 22, 37], ⟨357, true, (5473/31250)⟩⟩, ⟨.polynomial 59, [4, 77, 62, 2, 32, 16, 41], ⟨46, true, (216033/1000000)⟩⟩, ⟨.polynomial 13, [71, 3, 34, 77, 18, 75, 54], ⟨256, true, (14331/100000)⟩⟩, ⟨.polynomial 16, [76, 8, 73, 71, 34, 68, 46], ⟨468, true, (83891/500000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (83891/500000)⟩, ⟨256, true, (14331/100000)⟩, ⟨46, true, (216033/1000000)⟩, ⟨357, true, (5473/31250)⟩, ⟨16, true, (97391/500000)⟩, ⟨26, true, (49163/500000)⟩, ⟨14, true, (202283/1000000)⟩, ⟨245, true, (120661/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [13, 68, 15, 84, 18, 69, 21], ⟨18, true, (23967/100000)⟩⟩, ⟨.polynomial 17, [42, 43, 39, 65, 77, 7, 79], ⟨57, false, (22067/100000)⟩⟩, ⟨.polynomial 17, [40, 66, 78, 8, 84, 80, 44], ⟨27, true, (248127/1000000)⟩⟩, ⟨.polynomial 19, [23, 67, 16, 32, 40, 69, 46], ⟨47, true, (9239/62500)⟩⟩, ⟨.polynomial 20, [39, 86, 27, 80, 26, 70, 63], ⟨578, true, (70853/500000)⟩⟩, ⟨.polynomial 61, [16, 9, 23, 74, 88, 36, 60], ⟨168, true, (12383/62500)⟩⟩, ⟨.polynomial 21, [71, 81, 22, 70, 41, 69, 52], ⟨178, true, (36943/250000)⟩⟩, ⟨.polynomial 22, [80, 87, 43, 75, 27, 7, 63], ⟨568, true, (21129/100000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (21129/100000)⟩, ⟨178, true, (36943/250000)⟩, ⟨168, true, (12383/62500)⟩, ⟨578, true, (70853/500000)⟩, ⟨47, true, (9239/62500)⟩, ⟨27, true, (248127/1000000)⟩, ⟨57, false, (22067/100000)⟩, ⟨18, true, (23967/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [5, 90, 84], ⟨25, true, (434127/1000000)⟩⟩, ⟨.polynomial 24, [93, 11, 19], ⟨34, true, (448761/1000000)⟩⟩, ⟨.polynomial 25, [65, 94, 18], ⟨56, false, (577963/1000000)⟩⟩, ⟨.polynomial 62, [39, 93, 14], ⟨35, true, (351129/500000)⟩⟩, ⟨.polynomial 26, [96, 16, 81], ⟨13, true, (190391/500000)⟩⟩, ⟨.polynomial 27, [9, 95, 79], ⟨45, true, (5216/15625)⟩⟩, ⟨.polynomial 29, [93, 91, 24], ⟨234, true, (10179/31250)⟩⟩, ⟨.polynomial 30, [94, 16, 23], ⟨235, true, (420277/1000000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (420277/1000000)⟩, ⟨234, true, (10179/31250)⟩, ⟨45, true, (5216/15625)⟩, ⟨13, true, (190391/500000)⟩, ⟨35, true, (351129/500000)⟩, ⟨56, false, (577963/1000000)⟩, ⟨34, true, (448761/1000000)⟩, ⟨25, true, (434127/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [95, 28, 85], ⟨123, true, (351963/1000000)⟩⟩, ⟨.polynomial 32, [94, 91, 17], ⟨248, true, (176891/500000)⟩⟩, ⟨.polynomial 33, [19, 92, 10], ⟨258, true, (1119/2500)⟩⟩, ⟨.polynomial 34, [31, 93, 13], ⟨128, true, (457091/1000000)⟩⟩, ⟨.polynomial 35, [83, 15, 13], ⟨158, true, (191239/500000)⟩⟩, ⟨.polynomial 63, [78, 48, 45], ⟨58, true, (98687/200000)⟩⟩, ⟨.polynomial 38, [36, 11], ⟨59, true, (31683/250000)⟩⟩, ⟨.polynomial 39, [37, 55], ⟨359, true, (90023/500000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (90023/500000)⟩, ⟨59, true, (31683/250000)⟩, ⟨58, true, (98687/200000)⟩, ⟨158, true, (191239/500000)⟩, ⟨128, true, (457091/1000000)⟩, ⟨258, true, (1119/2500)⟩, ⟨248, true, (176891/500000)⟩, ⟨123, true, (351963/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [82, 100, 106, 21, 14, 9, 97], ⟨347, true, (110111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [83, 101, 107, 22, 3, 6], ⟨578, true, (36503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [81, 34, 45, 110, 13, 39], ⟨16, true, (39579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [82, 35, 46, 111, 79, 3], ⟨369, false, (9787/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [82, 97, 1, 112, 18, 100], ⟨346, true, (73709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [83, 98, 2, 113, 17, 99], ⟨356, true, (3689/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 99, 3, 114, 16, 103, 97], ⟨456, true, (96187/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [85, 100, 4, 115, 9, 42, 10], ⟨568, true, (11341/50000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (11341/50000)⟩, ⟨456, true, (96187/500000)⟩, ⟨356, true, (3689/20000)⟩, ⟨346, true, (73709/500000)⟩, ⟨369, false, (9787/31250)⟩, ⟨16, true, (39579/200000)⟩, ⟨578, true, (36503/250000)⟩, ⟨347, true, (110111/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨568, true, (11341/50000)⟩, ⟨456, true, (96187/500000)⟩, ⟨356, true, (3689/20000)⟩, ⟨346, true, (73709/500000)⟩, ⟨369, false, (9787/31250)⟩, ⟨16, true, (39579/200000)⟩, ⟨578, true, (36503/250000)⟩, ⟨347, true, (110111/500000)⟩, ⟨59, true, (31683/250000)⟩, ⟨58, true, (98687/200000)⟩, ⟨128, true, (457091/1000000)⟩, ⟨248, true, (176891/500000)⟩, ⟨123, true, (351963/1000000)⟩, ⟨235, true, (420277/1000000)⟩, ⟨234, true, (10179/31250)⟩, ⟨45, true, (5216/15625)⟩, ⟨13, true, (190391/500000)⟩, ⟨35, true, (351129/500000)⟩, ⟨34, true, (448761/1000000)⟩, ⟨25, true, (434127/1000000)⟩, ⟨178, true, (36943/250000)⟩, ⟨168, true, (12383/62500)⟩, ⟨57, false, (22067/100000)⟩, ⟨18, true, (23967/100000)⟩, ⟨468, true, (83891/500000)⟩, ⟨256, true, (14331/100000)⟩, ⟨46, true, (216033/1000000)⟩, ⟨357, true, (5473/31250)⟩, ⟨48, true, (65809/250000)⟩, ⟨367, true, (121671/1000000)⟩, ⟨67, true, (26693/125000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨125, true, (21001/50000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (14626270601/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 30, 31, 32, 33, 34, 35, 55, 57, 59, 62, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [32, 29, 30, 78, 49, 22], ⟨56, false, (285769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 4, 72, 74, 20, 18, 16], ⟨56, true, (416237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [44, 5, 73, 75, 36, 66, 63], ⟨156, true, (89301/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 6, 74, 76, 73, 30, 63], ⟨567, true, (52917/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [43, 28, 72, 75, 76, 14], ⟨126, true, (170947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 62, 63, 65, 23, 22, 21], ⟨37, true, (28907/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 63, 64, 66, 32, 4, 11], ⟨67, true, (123761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 64, 65, 67, 35, 16, 30], ⟨78, true, (29787/100000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (29787/100000)⟩, ⟨67, true, (123761/500000)⟩, ⟨37, true, (28907/62500)⟩, ⟨126, true, (170947/1000000)⟩, ⟨567, true, (52917/500000)⟩, ⟨156, true, (89301/250000)⟩, ⟨56, true, (416237/1000000)⟩, ⟨56, false, (285769/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 65, 66, 68, 22, 21, 20], ⟨237, true, (14043/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [45, 66, 67, 69, 80, 34, 4], ⟨267, true, (23983/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 67, 68, 70, 13, 12, 73], ⟨367, true, (123611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 68, 69, 71, 35, 11, 32], ⟨678, true, (186539/1000000)⟩⟩, ⟨.polynomial 41, [23, 63], ⟨48, true, (135729/500000)⟩⟩, ⟨.polynomial 43, [91, 39, 16], ⟨34, true, (456451/1000000)⟩⟩, ⟨.polynomial 44, [63, 92, 12], ⟨356, false, (345693/1000000)⟩⟩, ⟨.polynomial 45, [9, 91, 42], ⟨35, true, (91331/125000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (91331/125000)⟩, ⟨356, false, (345693/1000000)⟩, ⟨34, true, (456451/1000000)⟩, ⟨48, true, (135729/500000)⟩, ⟨678, true, (186539/1000000)⟩, ⟨367, true, (123611/1000000)⟩, ⟨267, true, (23983/200000)⟩, ⟨237, true, (14043/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 64, [94, 21, 79], ⟨13, true, (76779/200000)⟩⟩, ⟨.polynomial 65, [95, 10, 6], ⟨37, true, (464133/1000000)⟩⟩, ⟨.polynomial 65, [50, 96, 7], ⟨67, false, (71717/200000)⟩⟩, ⟨.polynomial 46, [95, 12, 15], ⟨56, true, (111589/250000)⟩⟩, ⟨.polynomial 47, [96, 12, 26], ⟨58, true, (268441/500000)⟩⟩, ⟨.polynomial 48, [94, 92, 24], ⟨234, true, (166709/500000)⟩⟩, ⟨.polynomial 49, [47, 90, 22], ⟨258, true, (46313/100000)⟩⟩, ⟨.polynomial 50, [18, 91, 44], ⟨128, true, (18483/40000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (18483/40000)⟩, ⟨258, true, (46313/100000)⟩, ⟨234, true, (166709/500000)⟩, ⟨58, true, (268441/500000)⟩, ⟨56, true, (111589/250000)⟩, ⟨67, false, (71717/200000)⟩, ⟨37, true, (464133/1000000)⟩, ⟨13, true, (76779/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 66, [14, 92, 12], ⟨278, true, (199727/500000)⟩⟩, ⟨.polynomial 51, [82, 31, 45], ⟨158, true, (12087/31250)⟩⟩, ⟨.polynomial 52, [22, 81, 80], ⟨569, true, (145917/500000)⟩⟩, ⟨.polynomial 53, [11, 102, 10, 35, 73], ⟨15, true, (143477/1000000)⟩⟩, ⟨.polynomial 3, [100, 96, 99, 4, 67], ⟨126, true, (85887/500000)⟩⟩, ⟨.polynomial 4, [13, 94, 106, 96, 79], ⟨358, true, (17891/125000)⟩⟩, ⟨.polynomial 5, [16, 93, 108, 96, 78], ⟨346, true, (29709/200000)⟩⟩, ⟨.polynomial 6, [14, 96, 108, 97, 81], ⟨138, true, (126107/500000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (126107/500000)⟩, ⟨346, true, (29709/200000)⟩, ⟨358, true, (17891/125000)⟩, ⟨126, true, (85887/500000)⟩, ⟨15, true, (143477/1000000)⟩, ⟨569, true, (145917/500000)⟩, ⟨158, true, (12087/31250)⟩, ⟨278, true, (199727/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨138, true, (126107/500000)⟩, ⟨346, true, (29709/200000)⟩, ⟨358, true, (17891/125000)⟩, ⟨126, true, (85887/500000)⟩, ⟨15, true, (143477/1000000)⟩, ⟨569, true, (145917/500000)⟩, ⟨158, true, (12087/31250)⟩, ⟨278, true, (199727/500000)⟩, ⟨258, true, (46313/100000)⟩, ⟨234, true, (166709/500000)⟩, ⟨58, true, (268441/500000)⟩, ⟨56, true, (111589/250000)⟩, ⟨67, false, (71717/200000)⟩, ⟨37, true, (464133/1000000)⟩, ⟨13, true, (76779/200000)⟩, ⟨35, true, (91331/125000)⟩, ⟨356, false, (345693/1000000)⟩, ⟨48, true, (135729/500000)⟩, ⟨367, true, (123611/1000000)⟩, ⟨237, true, (14043/40000)⟩, ⟨78, true, (29787/100000)⟩, ⟨67, true, (123761/500000)⟩, ⟨567, true, (52917/500000)⟩, ⟨156, true, (89301/250000)⟩, ⟨56, false, (285769/500000)⟩, ⟨568, true, (11341/50000)⟩, ⟨456, true, (96187/500000)⟩, ⟨369, false, (9787/31250)⟩, ⟨347, true, (110111/500000)⟩, ⟨248, true, (176891/500000)⟩, ⟨45, true, (5216/15625)⟩, ⟨25, true, (434127/1000000)⟩, ⟨256, true, (14331/100000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (14626270601/62500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 28, 29, 31, 32, 33, 36, 39, 43, 47, 51, 57, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [15, 63, 78, 64, 49], ⟨356, true, (188611/1000000)⟩⟩, ⟨.polynomial 54, [10, 62, 73, 68, 36], ⟨245, true, (244431/1000000)⟩⟩, ⟨.polynomial 67, [32, 24, 78, 28, 26], ⟨457, true, (46559/500000)⟩⟩, ⟨.polynomial 56, [14, 71, 77, 35, 36], ⟨26, true, (21117/200000)⟩⟩, ⟨.polynomial 57, [82, 27, 15, 67, 20], ⟨16, true, (216177/1000000)⟩⟩, ⟨.polynomial 58, [18, 75, 81, 24, 41], ⟨357, true, (91701/500000)⟩⟩, ⟨.polynomial 68, [82, 13, 26, 76, 42], ⟨578, true, (156881/1000000)⟩⟩, ⟨.polynomial 59, [5, 81, 67, 3, 36, 18, 46], ⟨46, true, (119001/500000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (119001/500000)⟩, ⟨578, true, (156881/1000000)⟩, ⟨357, true, (91701/500000)⟩, ⟨16, true, (216177/1000000)⟩, ⟨26, true, (21117/200000)⟩, ⟨457, true, (46559/500000)⟩, ⟨245, true, (244431/1000000)⟩, ⟨356, true, (188611/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 13, [75, 4, 38, 81, 23, 79, 59], ⟨256, true, (150901/1000000)⟩⟩, ⟨.polynomial 16, [80, 9, 77, 75, 38, 72, 51], ⟨468, true, (169871/1000000)⟩⟩, ⟨.polynomial 69, [40, 73, 71, 88, 14, 11, 26], ⟨14, true, (226517/1000000)⟩⟩, ⟨.polynomial 60, [15, 73, 17, 89, 21, 74, 27], ⟨18, true, (287087/1000000)⟩⟩, ⟨.polynomial 17, [43, 71, 82, 1, 88, 84, 49], ⟨27, true, (51803/200000)⟩⟩, ⟨.polynomial 70, [28, 72, 7, 2, 89, 79, 47], ⟨145, true, (280391/1000000)⟩⟩, ⟨.polynomial 19, [29, 73, 18, 42, 28, 11, 52], ⟨47, true, (39563/250000)⟩⟩, ⟨.polynomial 61, [17, 10, 25, 78, 92, 38, 65], ⟨168, true, (52791/250000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (52791/250000)⟩, ⟨47, true, (39563/250000)⟩, ⟨145, true, (280391/1000000)⟩, ⟨27, true, (51803/200000)⟩, ⟨18, true, (287087/1000000)⟩, ⟨14, true, (226517/1000000)⟩, ⟨468, true, (169871/1000000)⟩, ⟨256, true, (150901/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [76, 85, 24, 75, 45, 74, 57], ⟨178, true, (152747/1000000)⟩⟩, ⟨.polynomial 23, [4, 93, 87], ⟨25, true, (89003/200000)⟩⟩, ⟨.polynomial 71, [14, 92, 86], ⟨28, true, (58317/200000)⟩⟩, ⟨.polynomial 24, [97, 11, 20], ⟨34, true, (479547/1000000)⟩⟩, ⟨.polynomial 25, [70, 98, 31], ⟨356, false, (157787/500000)⟩⟩, ⟨.polynomial 62, [34, 97, 15], ⟨35, true, (148107/200000)⟩⟩, ⟨.polynomial 62, [72, 35, 16], ⟨57, false, (41479/200000)⟩⟩, ⟨.polynomial 26, [101, 18, 86], ⟨13, true, (402177/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (402177/1000000)⟩, ⟨57, false, (41479/200000)⟩, ⟨35, true, (148107/200000)⟩, ⟨356, false, (157787/500000)⟩, ⟨34, true, (479547/1000000)⟩, ⟨28, true, (58317/200000)⟩, ⟨25, true, (89003/200000)⟩, ⟨178, true, (152747/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [9, 100, 21], ⟨45, true, (34437/100000)⟩⟩, ⟨.polynomial 72, [101, 45, 18], ⟨58, true, (547751/1000000)⟩⟩, ⟨.polynomial 29, [99, 97, 27], ⟨234, true, (66909/200000)⟩⟩, ⟨.polynomial 30, [100, 18, 26], ⟨235, true, (6758/15625)⟩⟩, ⟨.polynomial 31, [101, 31, 91], ⟨123, true, (178887/500000)⟩⟩, ⟨.polynomial 32, [100, 97, 19], ⟨248, true, (355871/1000000)⟩⟩, ⟨.polynomial 33, [21, 98, 55], ⟨258, true, (470721/1000000)⟩⟩, ⟨.polynomial 34, [34, 99, 15], ⟨128, true, (237969/500000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (237969/500000)⟩, ⟨258, true, (470721/1000000)⟩, ⟨248, true, (355871/1000000)⟩, ⟨123, true, (178887/500000)⟩, ⟨235, true, (6758/15625)⟩, ⟨234, true, (66909/200000)⟩, ⟨58, true, (547751/1000000)⟩, ⟨45, true, (34437/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [90, 25, 15], ⟨158, true, (100657/250000)⟩⟩, ⟨.polynomial 38, [38, 57], ⟨59, true, (128789/1000000)⟩⟩, ⟨.polynomial 73, [29, 46], ⟨17, true, (140401/1000000)⟩⟩, ⟨.polynomial 39, [40, 62], ⟨359, true, (202491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [89, 106, 112, 23, 16, 9, 103], ⟨347, true, (226367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 107, 113, 24, 54, 7, 97], ⟨478, true, (161477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [91, 108, 114, 25, 12, 7], ⟨578, true, (158027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 107, 113, 35, 4, 108, 22], ⟨167, true, (163659/1000000)⟩⟩]
def state23 : List Endpoint := [⟨167, true, (163659/1000000)⟩, ⟨578, true, (158027/1000000)⟩, ⟨478, true, (161477/1000000)⟩, ⟨347, true, (226367/1000000)⟩, ⟨359, true, (202491/1000000)⟩, ⟨17, true, (140401/1000000)⟩, ⟨59, true, (128789/1000000)⟩, ⟨158, true, (100657/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨167, true, (163659/1000000)⟩, ⟨578, true, (158027/1000000)⟩, ⟨478, true, (161477/1000000)⟩, ⟨347, true, (226367/1000000)⟩, ⟨359, true, (202491/1000000)⟩, ⟨17, true, (140401/1000000)⟩, ⟨59, true, (128789/1000000)⟩, ⟨158, true, (100657/250000)⟩, ⟨128, true, (237969/500000)⟩, ⟨248, true, (355871/1000000)⟩, ⟨123, true, (178887/500000)⟩, ⟨235, true, (6758/15625)⟩, ⟨234, true, (66909/200000)⟩, ⟨58, true, (547751/1000000)⟩, ⟨45, true, (34437/100000)⟩, ⟨13, true, (402177/1000000)⟩, ⟨57, false, (41479/200000)⟩, ⟨35, true, (148107/200000)⟩, ⟨356, false, (157787/500000)⟩, ⟨34, true, (479547/1000000)⟩, ⟨28, true, (58317/200000)⟩, ⟨25, true, (89003/200000)⟩, ⟨168, true, (52791/250000)⟩, ⟨47, true, (39563/250000)⟩, ⟨145, true, (280391/1000000)⟩, ⟨18, true, (287087/1000000)⟩, ⟨468, true, (169871/1000000)⟩, ⟨256, true, (150901/1000000)⟩, ⟨46, true, (119001/500000)⟩, ⟨357, true, (91701/500000)⟩, ⟨356, true, (188611/1000000)⟩, ⟨358, true, (17891/125000)⟩, ⟨15, true, (143477/1000000)⟩, ⟨56, true, (111589/250000)⟩, ⟨48, true, (135729/500000)⟩, ⟨367, true, (123611/1000000)⟩, ⟨67, true, (123761/500000)⟩, ⟨567, true, (52917/500000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨245, false, (39991134209/62500000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨24, false, (291191914313/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 34, 39, 42, 44, 51, 57, 58, 61, 62, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [54, 30, 33, 80, 15, 32], ⟨16, true, (112791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [55, 31, 34, 81, 52, 5], ⟨369, false, (138977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 68, 1, 82, 21, 71], ⟨346, true, (151931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [56, 69, 2, 83, 20, 70], ⟨356, true, (190061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 70, 3, 84, 18, 74, 28], ⟨456, true, (48531/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [58, 71, 4, 85, 18, 36, 12], ⟨568, true, (120243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [45, 41, 42, 86, 61, 29], ⟨46, false, (446671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [46, 42, 43, 87, 61, 23], ⟨56, false, (141627/250000)⟩⟩]
def state24 : List Endpoint := [⟨56, false, (141627/250000)⟩, ⟨46, false, (446671/1000000)⟩, ⟨568, true, (120243/500000)⟩, ⟨456, true, (48531/250000)⟩, ⟨356, true, (190061/1000000)⟩, ⟨346, true, (151931/1000000)⟩, ⟨369, false, (138977/500000)⟩, ⟨16, true, (112791/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 45, 44, 86, 56, 84], ⟨78, false, (133309/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,4, true⟩, [1, 46, 45, 87, 67, 54, 82], ⟨247, false, (508813/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [2, 47, 46, 88, 25, 52, 76], ⟨137, false, (29029/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [3, 48, 47, 89, 25, 6], ⟨457, true, (48101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 9, 85, 87, 84, 41, 0], ⟨567, true, (53813/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [57, 39, 84, 86, 87, 21], ⟨126, true, (174073/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [57, 8, 85, 41, 35, 34], ⟨26, true, (53349/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 77, 78, 3, 34, 32, 30], ⟨37, true, (24471/50000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (24471/50000)⟩, ⟨26, true, (53349/500000)⟩, ⟨126, true, (174073/1000000)⟩, ⟨567, true, (53813/500000)⟩, ⟨457, true, (48101/500000)⟩, ⟨137, false, (29029/62500)⟩, ⟨247, false, (508813/1000000)⟩, ⟨78, false, (133309/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 78, 79, 4, 44, 49, 15], ⟨67, true, (274519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 79, 80, 5, 51, 30, 42], ⟨78, true, (332833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 80, 81, 6, 30, 29, 28], ⟨237, true, (180073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [60, 81, 82, 7, 92, 46, 5], ⟨267, true, (491/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 82, 83, 8, 17, 16, 86], ⟨367, true, (15717/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [62, 83, 84, 9, 47, 15, 43], ⟨678, true, (96827/500000)⟩⟩, ⟨.polynomial 42, [7, 98, 93], ⟨28, true, (146349/500000)⟩⟩, ⟨.polynomial 43, [103, 51, 20], ⟨34, true, (482933/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (482933/1000000)⟩, ⟨28, true, (146349/500000)⟩, ⟨678, true, (96827/500000)⟩, ⟨367, true, (15717/125000)⟩, ⟨267, true, (491/4000)⟩, ⟨237, true, (180073/500000)⟩, ⟨78, true, (332833/1000000)⟩, ⟨67, true, (274519/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [8, 102, 53], ⟨35, true, (382911/500000)⟩⟩, ⟨.polynomial 45, [79, 9, 103], ⟨357, false, (27251/100000)⟩⟩, ⟨.polynomial 64, [106, 25, 92], ⟨13, true, (205791/500000)⟩⟩, ⟨.polynomial 65, [107, 10, 6], ⟨37, true, (98651/200000)⟩⟩, ⟨.polynomial 74, [51, 106, 16], ⟨45, true, (173727/500000)⟩⟩, ⟨.polynomial 46, [107, 12, 16], ⟨56, true, (95029/200000)⟩⟩, ⟨.polynomial 47, [108, 12, 31], ⟨58, true, (29193/50000)⟩⟩, ⟨.polynomial 75, [106, 58, 27], ⟨235, true, (216981/500000)⟩⟩]
def state27 : List Endpoint := [⟨235, true, (216981/500000)⟩, ⟨58, true, (29193/50000)⟩, ⟨56, true, (95029/200000)⟩, ⟨45, true, (173727/500000)⟩, ⟨37, true, (98651/200000)⟩, ⟨13, true, (205791/500000)⟩, ⟨357, false, (27251/100000)⟩, ⟨35, true, (382911/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨235, true, (216981/500000)⟩, ⟨58, true, (29193/50000)⟩, ⟨56, true, (95029/200000)⟩, ⟨45, true, (173727/500000)⟩, ⟨37, true, (98651/200000)⟩, ⟨13, true, (205791/500000)⟩, ⟨357, false, (27251/100000)⟩, ⟨35, true, (382911/500000)⟩, ⟨34, true, (482933/1000000)⟩, ⟨28, true, (146349/500000)⟩, ⟨678, true, (96827/500000)⟩, ⟨367, true, (15717/125000)⟩, ⟨267, true, (491/4000)⟩, ⟨237, true, (180073/500000)⟩, ⟨78, true, (332833/1000000)⟩, ⟨67, true, (274519/1000000)⟩, ⟨126, true, (174073/1000000)⟩, ⟨567, true, (53813/500000)⟩, ⟨457, true, (48101/500000)⟩, ⟨137, false, (29029/62500)⟩, ⟨247, false, (508813/1000000)⟩, ⟨78, false, (133309/250000)⟩, ⟨56, false, (141627/250000)⟩, ⟨46, false, (446671/1000000)⟩, ⟨456, true, (48531/250000)⟩, ⟨369, false, (138977/500000)⟩, ⟨167, true, (163659/1000000)⟩, ⟨478, true, (161477/1000000)⟩, ⟨347, true, (226367/1000000)⟩, ⟨17, true, (140401/1000000)⟩, ⟨59, true, (128789/1000000)⟩, ⟨248, true, (355871/1000000)⟩, ⟨356, false, (157787/500000)⟩, ⟨25, true, (89003/200000)⟩, ⟨168, true, (52791/250000)⟩, ⟨256, true, (150901/1000000)⟩, ⟨357, true, (91701/500000)⟩, ⟨568, false, (519377/1000000)⟩, ⟨37, false, (143799/250000)⟩, ⟨27, false, (6459/15625)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨258, false, (100032570601/125000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨123, false, (49736091/78125000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨345, true, (14507/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (28679839343/50000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 32, 34, 35, 37, 38, 41, 50, 53, 54, 59, 61, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [16, 68, 34], ⟨128, true, (478237/1000000)⟩⟩, ⟨.polynomial 66, [13, 69, 11], ⟨278, true, (102351/250000)⟩⟩, ⟨.polynomial 76, [20, 62, 61], ⟨145, true, (141101/500000)⟩⟩, ⟨.polynomial 77, [62, 20, 29], ⟨156, true, (72857/200000)⟩⟩, ⟨.polynomial 52, [21, 61, 60], ⟨569, true, (146813/500000)⟩⟩, ⟨.polynomial 53, [12, 79, 10, 35, 54], ⟨15, true, (152861/1000000)⟩⟩, ⟨.polynomial 3, [77, 74, 76, 5, 49], ⟨126, true, (87227/500000)⟩⟩, ⟨.polynomial 5, [15, 70, 84, 73, 58], ⟨346, true, (38107/250000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (38107/250000)⟩, ⟨126, true, (87227/500000)⟩, ⟨15, true, (152861/1000000)⟩, ⟨569, true, (146813/500000)⟩, ⟨156, true, (72857/200000)⟩, ⟨145, true, (141101/500000)⟩, ⟨278, true, (102351/250000)⟩, ⟨128, true, (478237/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [13, 73, 84, 74, 61], ⟨138, true, (255613/1000000)⟩⟩, ⟨.polynomial 78, [16, 20, 86, 45, 47], ⟨356, true, (197059/1000000)⟩⟩, ⟨.polynomial 79, [81, 37, 41, 70, 30], ⟨148, true, (123541/500000)⟩⟩, ⟨.polynomial 80, [44, 78, 14, 11, 63], ⟨245, true, (6297/25000)⟩⟩, ⟨.polynomial 81, [19, 81, 87, 12, 67], ⟨357, true, (2327/12500)⟩⟩, ⟨.polynomial 82, [7, 0, 88, 77, 65], ⟨157, true, (46881/500000)⟩⟩, ⟨.polynomial 67, [17, 31, 89, 38, 36], ⟨457, true, (97877/1000000)⟩⟩, ⟨.polynomial 56, [17, 83, 88, 50, 52], ⟨26, true, (1121/10000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (1121/10000)⟩, ⟨457, true, (97877/1000000)⟩, ⟨157, true, (46881/500000)⟩, ⟨357, true, (2327/12500)⟩, ⟨245, true, (6297/25000)⟩, ⟨148, true, (123541/500000)⟩, ⟨356, true, (197059/1000000)⟩, ⟨138, true, (255613/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [93, 12, 18, 79, 48], ⟨16, true, (12369/50000)⟩⟩, ⟨.polynomial 58, [21, 86, 92, 30, 23], ⟨27, true, (291241/1000000)⟩⟩, ⟨.polynomial 58, [22, 87, 93, 31, 57], ⟨357, true, (38399/200000)⟩⟩, ⟨.polynomial 68, [94, 17, 33, 88, 58], ⟨578, true, (83493/500000)⟩⟩, ⟨.polynomial 83, [24, 80, 49, 48, 39], ⟨47, true, (20899/125000)⟩⟩, ⟨.polynomial 9, [30, 82, 22, 52, 63], ⟨48, true, (146827/500000)⟩⟩, ⟨.polynomial 84, [88, 97, 82, 29, 50, 16, 70], ⟨137, true, (247221/1000000)⟩⟩, ⟨.polynomial 85, [83, 24, 50, 17, 12, 98, 71], ⟨178, true, (39983/250000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (39983/250000)⟩, ⟨137, true, (247221/1000000)⟩, ⟨48, true, (146827/500000)⟩, ⟨47, true, (20899/125000)⟩, ⟨578, true, (83493/500000)⟩, ⟨357, true, (38399/200000)⟩, ⟨27, true, (291241/1000000)⟩, ⟨16, true, (12369/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [12, 97, 85, 8, 55, 26, 66], ⟨46, true, (31699/125000)⟩⟩, ⟨.polynomial 86, [92, 98, 86, 102, 90, 27, 48], ⟨358, true, (9281/62500)⟩⟩, ⟨.polynomial 87, [87, 30, 0, 5, 91, 101, 47], ⟨345, true, (74403/500000)⟩⟩, ⟨.polynomial 13, [0, 11, 30, 99, 34, 97, 80], ⟨256, true, (158693/1000000)⟩⟩, ⟨.polynomial 88, [36, 97, 1, 10, 31, 41, 80], ⟨247, true, (249593/1000000)⟩⟩, ⟨.polynomial 16, [99, 20, 97, 95, 60, 92, 73], ⟨468, true, (170673/1000000)⟩⟩, ⟨.polynomial 69, [33, 93, 27, 107, 24, 22, 62], ⟨14, true, (129697/500000)⟩⟩, ⟨.polynomial 70, [38, 91, 12, 0, 106, 97, 69], ⟨145, true, (300437/1000000)⟩⟩]
def state31 : List Endpoint := [⟨145, true, (300437/1000000)⟩, ⟨14, true, (129697/500000)⟩, ⟨468, true, (170673/1000000)⟩, ⟨247, true, (249593/1000000)⟩, ⟨256, true, (158693/1000000)⟩, ⟨345, true, (74403/500000)⟩, ⟨358, true, (9281/62500)⟩, ⟨46, true, (31699/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨145, true, (300437/1000000)⟩, ⟨468, true, (170673/1000000)⟩, ⟨247, true, (249593/1000000)⟩, ⟨256, true, (158693/1000000)⟩, ⟨345, true, (74403/500000)⟩, ⟨358, true, (9281/62500)⟩, ⟨46, true, (31699/125000)⟩, ⟨178, true, (39983/250000)⟩, ⟨137, true, (247221/1000000)⟩, ⟨48, true, (146827/500000)⟩, ⟨578, true, (83493/500000)⟩, ⟨357, true, (38399/200000)⟩, ⟨27, true, (291241/1000000)⟩, ⟨16, true, (12369/50000)⟩, ⟨26, true, (1121/10000)⟩, ⟨457, true, (97877/1000000)⟩, ⟨157, true, (46881/500000)⟩, ⟨356, true, (197059/1000000)⟩, ⟨346, true, (38107/250000)⟩, ⟨126, true, (87227/500000)⟩, ⟨15, true, (152861/1000000)⟩, ⟨569, true, (146813/500000)⟩, ⟨56, true, (95029/200000)⟩, ⟨37, true, (98651/200000)⟩, ⟨13, true, (205791/500000)⟩, ⟨35, true, (382911/500000)⟩, ⟨367, true, (15717/125000)⟩, ⟨78, true, (332833/1000000)⟩, ⟨67, true, (274519/1000000)⟩, ⟨567, true, (53813/500000)⟩, ⟨369, false, (138977/500000)⟩, ⟨347, true, (226367/1000000)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨135, false, (85493/100000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨15, false, (1585980643/2500000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨38, false, (2794121791/6250000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨28, false, (13449760781/31250000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (138988499097/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 22, 24, 25, 26, 27, 34, 36, 37, 39, 43, 46, 47, 49, 57, 60, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [25, 49, 20, 31, 24, 15, 33], ⟨47, true, (170901/1000000)⟩⟩, ⟨.polynomial 23, [13, 63, 58], ⟨25, true, (477241/1000000)⟩⟩, ⟨.polynomial 89, [0, 46, 38], ⟨258, false, (798279/1000000)⟩⟩, ⟨.polynomial 71, [17, 63, 59], ⟨28, true, (2981/10000)⟩⟩, ⟨.polynomial 24, [68, 10, 22], ⟨34, true, (24951/50000)⟩⟩, ⟨.polynomial 25, [47, 69, 22], ⟨56, false, (564871/1000000)⟩⟩, ⟨.polynomial 25, [48, 70, 28], ⟨356, false, (57357/200000)⟩⟩, ⟨.polynomial 62, [30, 69, 18], ⟨35, true, (3113/4000)⟩⟩]
def state32 : List Endpoint := [⟨35, true, (3113/4000)⟩, ⟨356, false, (57357/200000)⟩, ⟨56, false, (564871/1000000)⟩, ⟨34, true, (24951/50000)⟩, ⟨28, true, (2981/10000)⟩, ⟨258, false, (798279/1000000)⟩, ⟨25, true, (477241/1000000)⟩, ⟨47, true, (170901/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 62, [50, 31, 19], ⟨57, false, (2121/12500)⟩⟩, ⟨.polynomial 62, [51, 71, 20], ⟨37, false, (113987/200000)⟩⟩, ⟨.polynomial 26, [74, 23, 62], ⟨13, true, (21669/50000)⟩⟩, ⟨.polynomial 90, [75, 1, 37], ⟨67, false, (351199/1000000)⟩⟩, ⟨.polynomial 27, [11, 74, 27], ⟨45, true, (180889/500000)⟩⟩, ⟨.polynomial 72, [75, 40, 23], ⟨58, true, (592819/1000000)⟩⟩, ⟨.polynomial 29, [73, 72, 32], ⟨234, true, (84607/250000)⟩⟩, ⟨.polynomial 30, [74, 18, 32], ⟨235, true, (28047/62500)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (28047/62500)⟩, ⟨234, true, (84607/250000)⟩, ⟨58, true, (592819/1000000)⟩, ⟨45, true, (180889/500000)⟩, ⟨67, false, (351199/1000000)⟩, ⟨13, true, (21669/50000)⟩, ⟨37, false, (113987/200000)⟩, ⟨57, false, (2121/12500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [75, 35, 68], ⟨123, true, (180227/500000)⟩⟩, ⟨.polynomial 32, [75, 73, 18], ⟨248, true, (356673/1000000)⟩⟩, ⟨.polynomial 35, [34, 28, 25], ⟨158, true, (10517/25000)⟩⟩, ⟨.polynomial 38, [40, 13], ⟨59, true, (65747/500000)⟩⟩, ⟨.polynomial 73, [33, 8], ⟨17, true, (162453/1000000)⟩⟩, ⟨.polynomial 39, [42, 51], ⟨359, true, (106923/500000)⟩⟩, ⟨.polynomial 91, [26], ⟨135, false, (425597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [68, 80, 85, 35, 18, 8, 27], ⟨347, true, (232567/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (232567/1000000)⟩, ⟨135, false, (425597/500000)⟩, ⟨359, true, (106923/500000)⟩, ⟨17, true, (162453/1000000)⟩, ⟨59, true, (65747/500000)⟩, ⟨158, true, (10517/25000)⟩, ⟨248, true, (356673/1000000)⟩, ⟨123, true, (180227/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 81, 86, 36, 33, 6, 74], ⟨478, true, (33009/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 81, 85, 39, 24, 27, 0], ⟨467, true, (184579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [68, 43, 48, 90, 15, 46], ⟨16, true, (16093/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [69, 44, 49, 91, 66, 5], ⟨369, false, (31169/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 39, 90, 51, 48, 81], ⟨157, true, (18961/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [70, 81, 2, 93, 24, 84], ⟨346, true, (77393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [71, 82, 3, 94, 17, 34, 30], ⟨456, true, (40451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [72, 83, 4, 95, 68, 8], ⟨156, false, (69463/100000)⟩⟩]
def state35 : List Endpoint := [⟨156, false, (69463/100000)⟩, ⟨456, true, (40451/200000)⟩, ⟨346, true, (77393/500000)⟩, ⟨157, true, (18961/200000)⟩, ⟨369, false, (31169/125000)⟩, ⟨16, true, (16093/62500)⟩, ⟨467, true, (184579/1000000)⟩, ⟨478, true, (33009/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 84, 5, 96, 18, 37, 13], ⟨568, true, (253533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [23, 59, 61, 97, 76, 32], ⟨46, false, (438913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [24, 60, 62, 98, 76, 25], ⟨56, false, (69313/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [25, 61, 63, 99, 27, 46], ⟨356, true, (101511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 87, 96, 100, 15, 44, 43], ⟨167, true, (89307/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [2, 66, 65, 99, 73, 97], ⟨78, false, (523753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [3, 67, 66, 100, 27, 15, 90], ⟨137, false, (110877/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [4, 68, 67, 101, 103, 32], ⟨367, false, (164973/1000000)⟩⟩]
def state36 : List Endpoint := [⟨367, false, (164973/1000000)⟩, ⟨137, false, (110877/250000)⟩, ⟨78, false, (523753/1000000)⟩, ⟨167, true, (89307/500000)⟩, ⟨356, true, (101511/500000)⟩, ⟨56, false, (69313/125000)⟩, ⟨46, false, (438913/1000000)⟩, ⟨568, true, (253533/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨367, false, (164973/1000000)⟩, ⟨137, false, (110877/250000)⟩, ⟨78, false, (523753/1000000)⟩, ⟨167, true, (89307/500000)⟩, ⟨356, true, (101511/500000)⟩, ⟨56, false, (69313/125000)⟩, ⟨46, false, (438913/1000000)⟩, ⟨568, true, (253533/1000000)⟩, ⟨156, false, (69463/100000)⟩, ⟨456, true, (40451/200000)⟩, ⟨346, true, (77393/500000)⟩, ⟨157, true, (18961/200000)⟩, ⟨369, false, (31169/125000)⟩, ⟨16, true, (16093/62500)⟩, ⟨467, true, (184579/1000000)⟩, ⟨347, true, (232567/1000000)⟩, ⟨17, true, (162453/1000000)⟩, ⟨59, true, (65747/500000)⟩, ⟨248, true, (356673/1000000)⟩, ⟨123, true, (180227/500000)⟩, ⟨235, true, (28047/62500)⟩, ⟨234, true, (84607/250000)⟩, ⟨45, true, (180889/500000)⟩, ⟨13, true, (21669/50000)⟩, ⟨37, false, (113987/200000)⟩, ⟨35, true, (3113/4000)⟩, ⟨356, false, (57357/200000)⟩, ⟨34, true, (24951/50000)⟩, ⟨28, true, (2981/10000)⟩, ⟨258, false, (798279/1000000)⟩, ⟨25, true, (477241/1000000)⟩, ⟨47, true, (170901/1000000)⟩, ⟨468, true, (170673/1000000)⟩, ⟨256, true, (158693/1000000)⟩, ⟨345, true, (74403/500000)⟩, ⟨46, true, (31699/125000)⟩, ⟨357, true, (38399/200000)⟩, ⟨56, true, (95029/200000)⟩, ⟨67, true, (274519/1000000)⟩, ⟨567, true, (53813/500000)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨248, false, (28036059911/50000000000)⟩, ⟨234, false, (46498263/78125000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨39, false, (101585680989/125000000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 23, 24, 25, 27, 29, 30, 32, 33, 35, 36, 37, 38, 39, 41, 43, 44, 46, 51, 62, 68, 69, 72, 74, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [5, 39, 38, 64, 22, 9], ⟨457, true, (5207/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 11, 61, 62, 60, 37, 0], ⟨567, true, (110209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,8, false⟩, [43, 34, 60, 62, 31, 56], ⟨568, false, (518053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [32, 10, 61, 36, 33, 31], ⟨26, true, (114859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 15, 57, 3, 31, 29, 27], ⟨37, true, (129949/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 16, 58, 4, 40, 42, 18], ⟨67, true, (150501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [46, 17, 59, 5, 27, 26, 25], ⟨237, true, (91689/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [47, 18, 60, 6, 17, 11, 62], ⟨367, true, (64653/500000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (64653/500000)⟩, ⟨237, true, (91689/250000)⟩, ⟨67, true, (150501/500000)⟩, ⟨37, true, (129949/250000)⟩, ⟨26, true, (114859/1000000)⟩, ⟨568, false, (518053/1000000)⟩, ⟨567, true, (110209/1000000)⟩, ⟨457, true, (5207/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [4, 70, 66], ⟨28, true, (300859/1000000)⟩⟩, ⟨.polynomial 43, [75, 44, 19], ⟨34, true, (250689/500000)⟩⟩, ⟨.polynomial 45, [5, 74, 46], ⟨35, true, (804791/1000000)⟩⟩, ⟨.polynomial 45, [58, 6, 75], ⟨357, false, (121067/500000)⟩⟩, ⟨.polynomial 64, [78, 25, 67], ⟨13, true, (13859/31250)⟩⟩, ⟨.polynomial 65, [79, 7, 5], ⟨37, true, (130827/250000)⟩⟩, ⟨.polynomial 65, [38, 80, 6], ⟨67, false, (347629/1000000)⟩⟩, ⟨.polynomial 74, [46, 79, 14], ⟨45, true, (368041/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (368041/1000000)⟩, ⟨67, false, (347629/1000000)⟩, ⟨37, true, (130827/250000)⟩, ⟨13, true, (13859/31250)⟩, ⟨357, false, (121067/500000)⟩, ⟨35, true, (804791/1000000)⟩, ⟨34, true, (250689/500000)⟩, ⟨28, true, (300859/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [80, 10, 14], ⟨56, true, (504211/1000000)⟩⟩, ⟨.polynomial 75, [78, 50, 21], ⟨235, true, (90943/200000)⟩⟩, ⟨.polynomial 77, [29, 16, 21], ⟨156, true, (95907/250000)⟩⟩, ⟨.polynomial 52, [17, 70, 69], ⟨569, true, (296209/1000000)⟩⟩, ⟨.polynomial 53, [9, 83, 7, 37, 65], ⟨15, true, (163853/1000000)⟩⟩, ⟨.polynomial 92, [51, 79, 12, 54, 50], ⟨26, true, (115407/1000000)⟩⟩, ⟨.polynomial 4, [11, 78, 87, 56, 70], ⟨358, true, (76803/500000)⟩⟩, ⟨.polynomial 5, [13, 78, 89, 80, 69], ⟨346, true, (38783/250000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (38783/250000)⟩, ⟨358, true, (76803/500000)⟩, ⟨26, true, (115407/1000000)⟩, ⟨15, true, (163853/1000000)⟩, ⟨569, true, (296209/1000000)⟩, ⟨156, true, (95907/250000)⟩, ⟨235, true, (90943/200000)⟩, ⟨56, true, (504211/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨346, true, (38783/250000)⟩, ⟨358, true, (76803/500000)⟩, ⟨26, true, (115407/1000000)⟩, ⟨15, true, (163853/1000000)⟩, ⟨569, true, (296209/1000000)⟩, ⟨156, true, (95907/250000)⟩, ⟨235, true, (90943/200000)⟩, ⟨56, true, (504211/1000000)⟩, ⟨45, true, (368041/1000000)⟩, ⟨67, false, (347629/1000000)⟩, ⟨37, true, (130827/250000)⟩, ⟨357, false, (121067/500000)⟩, ⟨35, true, (804791/1000000)⟩, ⟨367, true, (64653/500000)⟩, ⟨237, true, (91689/250000)⟩, ⟨67, true, (150501/500000)⟩, ⟨568, false, (518053/1000000)⟩, ⟨567, true, (110209/1000000)⟩, ⟨367, false, (164973/1000000)⟩, ⟨137, false, (110877/250000)⟩, ⟨78, false, (523753/1000000)⟩, ⟨167, true, (89307/500000)⟩, ⟨56, false, (69313/125000)⟩, ⟨46, false, (438913/1000000)⟩, ⟨156, false, (69463/100000)⟩, ⟨456, true, (40451/200000)⟩, ⟨369, false, (31169/125000)⟩, ⟨467, true, (184579/1000000)⟩, ⟨347, true, (232567/1000000)⟩, ⟨17, true, (162453/1000000)⟩, ⟨248, true, (356673/1000000)⟩, ⟨356, false, (57357/200000)⟩, ⟨258, false, (798279/1000000)⟩, ⟨256, true, (158693/1000000)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨58, false, (42256361371/50000000000)⟩, ⟨45, false, (318763956613/500000000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨34, false, (75753501043/100000000000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (5568432373/10000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 36, 38, 39, 40, 42, 50, 53, 57, 64, 67, 68, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [12, 48, 53, 6, 11], ⟨25, true, (483757/1000000)⟩⟩, ⟨.polynomial 93, [0, 26, 9, 34, 23], ⟨245, true, (281779/1000000)⟩⟩, ⟨.polynomial 94, [14, 45, 10, 3, 37], ⟨345, true, (77727/500000)⟩⟩, ⟨.polynomial 95, [6, 7, 10, 44, 27], ⟨59, true, (137377/1000000)⟩⟩, ⟨.polynomial 96, [6, 29, 11, 53, 27], ⟨256, true, (10001/62500)⟩⟩, ⟨.polynomial 56, [12, 52, 56, 0, 21], ⟨26, true, (2981/25000)⟩⟩, ⟨.polynomial 57, [60, 11, 13, 50, 37], ⟨16, true, (35989/125000)⟩⟩, ⟨.polynomial 97, [61, 24, 14, 20, 16], ⟨356, true, (27129/125000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (27129/125000)⟩, ⟨16, true, (35989/125000)⟩, ⟨26, true, (2981/25000)⟩, ⟨256, true, (10001/62500)⟩, ⟨59, true, (137377/1000000)⟩, ⟨345, true, (77727/500000)⟩, ⟨245, true, (281779/1000000)⟩, ⟨25, true, (483757/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [18, 56, 61, 22, 19], ⟨27, true, (17093/50000)⟩⟩, ⟨.polynomial 83, [19, 51, 38, 37, 28], ⟨47, true, (4873/25000)⟩⟩, ⟨.polynomial 98, [20, 27, 63, 23, 19], ⟨357, true, (200497/1000000)⟩⟩, ⟨.polynomial 99, [1, 28, 64, 38, 20], ⟨457, true, (4447/40000)⟩⟩, ⟨.polynomial 100, [65, 33, 41, 29, 21], ⟨157, true, (49643/500000)⟩⟩, ⟨.polynomial 101, [59, 20, 57, 21, 13, 16, 51], ⟨146, true, (12443/31250)⟩⟩, ⟨.polynomial 84, [60, 67, 56, 26, 42, 17, 50], ⟨137, true, (129201/500000)⟩⟩, ⟨.polynomial 84, [61, 68, 57, 27, 43, 18, 34], ⟨45, true, (92861/250000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (92861/250000)⟩, ⟨137, true, (129201/500000)⟩, ⟨146, true, (12443/31250)⟩, ⟨157, true, (49643/500000)⟩, ⟨457, true, (4447/40000)⟩, ⟨357, true, (200497/1000000)⟩, ⟨47, true, (4873/25000)⟩, ⟨27, true, (17093/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 102, [60, 69, 29, 19, 1, 23, 54], ⟨167, true, (5853/31250)⟩⟩, ⟨.polynomial 59, [15, 68, 60, 11, 47, 24, 49], ⟨46, true, (272001/1000000)⟩⟩, ⟨.polynomial 86, [15, 69, 61, 72, 63, 25, 41], ⟨358, true, (159479/1000000)⟩⟩, ⟨.polynomial 87, [62, 29, 0, 9, 64, 72, 39], ⟨345, true, (84393/500000)⟩⟩, ⟨.polynomial 13, [0, 14, 4, 70, 32, 69, 59], ⟨256, true, (17097/100000)⟩⟩, ⟨.polynomial 103, [63, 75, 50, 21, 11, 65, 39], ⟨14, true, (315071/1000000)⟩⟩, ⟨.polynomial 104, [63, 76, 74, 14, 18, 66, 48], ⟨15, true, (41717/250000)⟩⟩, ⟨.polynomial 18, [30, 65, 40, 1, 76, 9, 32], ⟨145, true, (341299/1000000)⟩⟩]
def state42 : List Endpoint := [⟨145, true, (341299/1000000)⟩, ⟨15, true, (41717/250000)⟩, ⟨14, true, (315071/1000000)⟩, ⟨256, true, (17097/100000)⟩, ⟨345, true, (84393/500000)⟩, ⟨358, true, (159479/1000000)⟩, ⟨46, true, (272001/1000000)⟩, ⟨167, true, (5853/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨145, true, (341299/1000000)⟩, ⟨15, true, (41717/250000)⟩, ⟨256, true, (17097/100000)⟩, ⟨345, true, (84393/500000)⟩, ⟨46, true, (272001/1000000)⟩, ⟨167, true, (5853/31250)⟩, ⟨157, true, (49643/500000)⟩, ⟨457, true, (4447/40000)⟩, ⟨357, true, (200497/1000000)⟩, ⟨47, true, (4873/25000)⟩, ⟨27, true, (17093/50000)⟩, ⟨356, true, (27129/125000)⟩, ⟨16, true, (35989/125000)⟩, ⟨346, true, (38783/250000)⟩, ⟨56, true, (504211/1000000)⟩, ⟨37, true, (130827/250000)⟩, ⟨367, true, (64653/500000)⟩, ⟨67, true, (150501/500000)⟩, ⟨567, true, (110209/1000000)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨13, false, (1585980643/2500000000)⟩, ⟨35, false, (85493/100000)⟩, ⟨25, false, (18730478401/31250000000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 3, 4, 6, 7, 11, 12, 13, 14, 15, 16, 17, 24, 31, 34, 37, 39, 41, 58, 61, 62, 64, 66, 68, 72, 74, 77, 78] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [28, 4, 13], ⟨34, true, (520133/1000000)⟩⟩, ⟨.polynomial 62, [16, 28, 9], ⟨35, true, (163361/200000)⟩⟩, ⟨.polynomial 26, [30, 14, 26], ⟨13, true, (59239/125000)⟩⟩, ⟨.polynomial 27, [12, 30, 10], ⟨45, true, (79819/200000)⟩⟩, ⟨.polynomial 30, [30, 6, 15], ⟨235, true, (240501/500000)⟩⟩, ⟨.polynomial 105, [11, 23, 10], ⟨156, true, (396791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [28, 31, 33, 16, 4, 1], ⟨357, true, (201369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [28, 18, 21, 35, 4, 8], ⟨16, true, (5953/20000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (5953/20000)⟩, ⟨357, true, (201369/1000000)⟩, ⟨156, true, (396791/1000000)⟩, ⟨235, true, (240501/500000)⟩, ⟨45, true, (79819/200000)⟩, ⟨13, true, (59239/125000)⟩, ⟨35, true, (163361/200000)⟩, ⟨34, true, (520133/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [29, 1, 35, 23, 29], ⟨37, false, (560561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [30, 2, 36, 24, 30], ⟨57, false, (130253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [30, 34, 2, 38, 6, 13, 10], ⟨456, true, (113919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,3, true⟩, [2, 27, 28, 39, 2], ⟨36, false, (130253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [3, 28, 29, 40, 33, 2], ⟨56, false, (268747/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [0, 31, 30, 40, 34, 1], ⟨37, false, (277123/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [1, 32, 31, 41, 10, 3], ⟨457, true, (121253/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [2, 33, 32, 42, 16, 9], ⟨157, true, (102869/1000000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (102869/1000000)⟩, ⟨457, true, (121253/1000000)⟩, ⟨37, false, (277123/500000)⟩, ⟨56, false, (268747/500000)⟩, ⟨36, false, (130253/1000000)⟩, ⟨456, true, (113919/500000)⟩, ⟨57, false, (130253/1000000)⟩, ⟨37, false, (560561/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨157, true, (102869/1000000)⟩, ⟨457, true, (121253/1000000)⟩, ⟨37, false, (277123/500000)⟩, ⟨13, true, (59239/125000)⟩, ⟨35, true, (163361/200000)⟩, ⟨34, true, (520133/1000000)⟩, ⟨145, false, (4431567627/10000000000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 13, 14, 15, 35, 39] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [6, 0, 7, 1, 5, 4, 3], ⟨37, true, (2783/5000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (2783/5000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 0) (u := 3) (low := (2783/5000)) (high := (277123/500000))
    hstate45 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmpm
