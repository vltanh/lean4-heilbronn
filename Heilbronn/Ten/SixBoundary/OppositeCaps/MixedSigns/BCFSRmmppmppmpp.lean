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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmppmp

/-! The scalar contradiction of the BC/FS route Rmmppmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-37020173043/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1262115393/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2221642969/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4663854853/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12405017309/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-124992512363/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2384739489/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44679092343/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((41606568129/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((60892148443/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21178403979/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (856354709/2500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (465523752401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((465523752401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (56026910317/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56026910317/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (11588/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((11588/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (468833/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((468833/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (865753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((865753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468833/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468833/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (555638223091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((555638223091/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (11588/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((11588/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109188723053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109188723053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (2533742273/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((2533742273/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (11588/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((11588/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (324318865577/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((324318865577/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (374609/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374609/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (3082869601/5500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3082869601/5500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (324318865577/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((324318865577/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (865753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((865753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (811738316809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((811738316809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (114387337/220000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((114387337/220000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (26647838833/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((26647838833/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (21178403979/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-21178403979/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (43973089683/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-43973089683/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (134247/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-134247/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (856354709/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-856354709/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1920818571/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1920818571/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (531167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-531167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 8 4 5 7 9
def clause : Clause := [[(-1,[457, 189]), (-1,[579, 148]), (-1,[479, 158]), (1,[459, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(-1,[257, 178]), (1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,2,4,1,7⟩
def clause : Clause := [[(-1,[249, 179]), (-1,[129, 479]), (1,[279, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 53, 27], ⟨17, false, (231319/500000)⟩⟩, ⟨.polynomial 1, [47, 45, 34], ⟨245, true, (72973/250000)⟩⟩, ⟨.polynomial 2, [61, 40, 58, 42, 20], ⟨358, true, (26749/250000)⟩⟩, ⟨.polynomial 3, [62, 39, 60, 40, 19], ⟨356, true, (76157/500000)⟩⟩, ⟨.polynomial 4, [62, 1, 60, 41, 21], ⟨138, true, (25707/125000)⟩⟩, ⟨.polynomial 5, [44, 36, 43, 39, 11], ⟨148, true, (14257/100000)⟩⟩, ⟨.polynomial 6, [65, 36, 58, 46, 9], ⟨45, true, (125163/500000)⟩⟩, ⟨.polynomial 7, [66, 34, 60, 44, 19], ⟨357, true, (76157/500000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (76157/500000)⟩, ⟨45, true, (125163/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨138, true, (25707/125000)⟩, ⟨356, true, (76157/500000)⟩, ⟨358, true, (26749/250000)⟩, ⟨245, true, (72973/250000)⟩, ⟨17, false, (231319/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 42, 62, 47, 13], ⟨14, true, (11581/50000)⟩⟩, ⟨.polynomial 9, [67, 34, 60, 46, 21], ⟨139, true, (116159/1000000)⟩⟩, ⟨.polynomial 10, [57, 32, 52, 39, 17], ⟨149, true, (4797/50000)⟩⟩, ⟨.polynomial 11, [43, 53, 34, 58, 39, 56, 11], ⟨127, true, (182943/1000000)⟩⟩, ⟨.polynomial 12, [49, 74, 66, 61, 70, 56, 29], ⟨126, true, (116999/1000000)⟩⟩, ⟨.polynomial 13, [35, 53, 41, 50, 2, 5, 16], ⟨147, true, (51573/500000)⟩⟩, ⟨.polynomial 14, [7, 4, 44, 72, 66, 53, 19], ⟨49, true, (132603/500000)⟩⟩, ⟨.polynomial 15, [13, 51, 59, 54, 61, 52, 25], ⟨456, true, (36211/200000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (36211/200000)⟩, ⟨49, true, (132603/500000)⟩, ⟨147, true, (51573/500000)⟩, ⟨126, true, (116999/1000000)⟩, ⟨127, true, (182943/1000000)⟩, ⟨149, true, (4797/50000)⟩, ⟨139, true, (116159/1000000)⟩, ⟨14, true, (11581/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 11, 57, 53, 59, 52, 26], ⟨568, true, (72823/500000)⟩⟩, ⟨.polynomial 17, [71, 45, 44, 2, 70, 6, 17], ⟨17, true, (25577/200000)⟩⟩, ⟨.polynomial 18, [82, 45, 65, 71, 81, 50, 31], ⟨257, true, (105783/1000000)⟩⟩, ⟨.polynomial 19, [51, 40, 42, 13, 47, 45, 19], ⟨178, true, (51399/500000)⟩⟩, ⟨.polynomial 20, [57, 70, 74, 55, 78, 3, 37], ⟨168, true, (26793/200000)⟩⟩, ⟨.polynomial 21, [61, 43, 58, 49, 60, 44, 22], ⟨379, true, (45861/250000)⟩⟩, ⟨.polynomial 22, [75, 4, 49], ⟨15, true, (62777/200000)⟩⟩, ⟨.polynomial 23, [69, 67, 7], ⟨245, true, (73411/200000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (73411/200000)⟩, ⟨15, true, (62777/200000)⟩, ⟨379, true, (45861/250000)⟩, ⟨168, true, (26793/200000)⟩, ⟨178, true, (51399/500000)⟩, ⟨257, true, (105783/1000000)⟩, ⟨17, true, (25577/200000)⟩, ⟨568, true, (72823/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 12, 51], ⟨125, true, (190863/500000)⟩⟩, ⟨.polynomial 25, [69, 66, 8], ⟨258, true, (165823/500000)⟩⟩, ⟨.polynomial 26, [13, 67, 5], ⟨128, true, (85991/250000)⟩⟩, ⟨.polynomial 27, [19, 5, 50], ⟨359, true, (214379/500000)⟩⟩, ⟨.polynomial 28, [60, 14, 55], ⟨145, true, (144573/500000)⟩⟩, ⟨.polynomial 29, [56, 53, 9], ⟨158, true, (144399/500000)⟩⟩, ⟨.polynomial 30, [7], ⟨13, true, (62777/200000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (355427/500000)⟩⟩]
def state3 : List Endpoint := [⟨134, false, (355427/500000)⟩, ⟨13, true, (62777/200000)⟩, ⟨158, true, (144399/500000)⟩, ⟨145, true, (144573/500000)⟩, ⟨359, true, (214379/500000)⟩, ⟨128, true, (85991/250000)⟩, ⟨258, true, (165823/500000)⟩, ⟨125, true, (190863/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [53, 79, 88, 95, 89, 81, 71], ⟨368, true, (23793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [53, 75, 84, 96, 25, 81, 28], ⟨146, true, (218889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [50, 1, 85, 92, 12, 72, 5], ⟨156, true, (66867/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [51, 2, 86, 93, 89, 28, 60], ⟨567, true, (102841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [52, 3, 87, 94, 88, 27, 58], ⟨169, true, (48421/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 65, 20, 91, 100, 82, 25], ⟨267, true, (2411/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [51, 66, 21, 92, 100, 13, 12], ⟨278, true, (149347/500000)⟩⟩]
def state4 : List Endpoint := [⟨278, true, (149347/500000)⟩, ⟨267, true, (2411/25000)⟩, ⟨169, true, (48421/500000)⟩, ⟨567, true, (102841/1000000)⟩, ⟨156, true, (66867/200000)⟩, ⟨146, true, (218889/1000000)⟩, ⟨368, true, (23793/200000)⟩, ⟨458, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [52, 67, 22, 93, 100, 48, 82], ⟨279, false, (251149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [53, 68, 23, 94, 97, 38, 36], ⟨378, true, (145803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 38, 86, 91, 105, 11, 19], ⟨16, true, (148397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [53, 79, 30, 92, 19, 83, 14], ⟨456, true, (37967/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 80, 31, 93, 18, 41, 14], ⟨568, true, (20659/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 81, 32, 94, 5, 3, 25], ⟨678, true, (69321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 69, 24, 38, 15, 23, 97], ⟨17, true, (35067/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [47, 70, 75, 79, 94, 22, 89], ⟨127, true, (114017/500000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (114017/500000)⟩, ⟨17, true, (35067/200000)⟩, ⟨678, true, (69321/500000)⟩, ⟨568, true, (20659/125000)⟩, ⟨456, true, (37967/200000)⟩, ⟨16, true, (148397/1000000)⟩, ⟨378, true, (145803/1000000)⟩, ⟨279, false, (251149/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨127, true, (114017/500000)⟩, ⟨17, true, (35067/200000)⟩, ⟨678, true, (69321/500000)⟩, ⟨568, true, (20659/125000)⟩, ⟨456, true, (37967/200000)⟩, ⟨16, true, (148397/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨267, true, (2411/25000)⟩, ⟨169, true, (48421/500000)⟩, ⟨567, true, (102841/1000000)⟩, ⟨156, true, (66867/200000)⟩, ⟨146, true, (218889/1000000)⟩, ⟨368, true, (23793/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (355427/500000)⟩, ⟨158, true, (144399/500000)⟩, ⟨145, true, (144573/500000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨257, true, (105783/1000000)⟩, ⟨147, true, (51573/500000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 26, 29, 34, 40, 42, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 101, 105, 107, 109, 110, 111, 112, 113] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [25, 48, 52, 55, 11, 10, 8], ⟨167, true, (168669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [26, 49, 53, 56, 23, 16, 47], ⟨178, true, (71009/500000)⟩⟩, ⟨.polynomial 33, [73, 7, 58], ⟨13, true, (334397/1000000)⟩⟩, ⟨.polynomial 34, [74, 71, 15], ⟨38, true, (60993/200000)⟩⟩, ⟨.polynomial 0, [74, 5, 55], ⟨15, true, (72267/200000)⟩⟩, ⟨.polynomial 1, [69, 68, 9], ⟨245, true, (75167/200000)⟩⟩, ⟨.polynomial 35, [25, 6, 57], ⟨125, true, (426817/1000000)⟩⟩, ⟨.polynomial 36, [70, 68, 10], ⟨258, true, (43909/125000)⟩⟩]
def state6 : List Endpoint := [⟨258, true, (43909/125000)⟩, ⟨125, true, (426817/1000000)⟩, ⟨245, true, (75167/200000)⟩, ⟨15, true, (72267/200000)⟩, ⟨38, true, (60993/200000)⟩, ⟨13, true, (334397/1000000)⟩, ⟨178, true, (71009/500000)⟩, ⟨167, true, (168669/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [15, 69, 10], ⟨278, true, (164041/500000)⟩⟩, ⟨.polynomial 38, [60, 18, 8], ⟨156, true, (36451/100000)⟩⟩, ⟨.polynomial 39, [61, 59, 8], ⟨158, true, (164009/500000)⟩⟩, ⟨.polynomial 2, [83, 69, 7, 71, 54], ⟨358, true, (11129/100000)⟩⟩, ⟨.polynomial 4, [9, 0, 8, 69, 54], ⟨138, true, (230091/1000000)⟩⟩, ⟨.polynomial 40, [73, 0, 71, 70, 27], ⟨358, true, (22589/200000)⟩⟩, ⟨.polynomial 5, [73, 68, 72, 30, 45], ⟨148, true, (144583/1000000)⟩⟩, ⟨.polynomial 8, [12, 31, 10, 74, 45], ⟨14, true, (29521/100000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (29521/100000)⟩, ⟨148, true, (144583/1000000)⟩, ⟨358, true, (22589/200000)⟩, ⟨138, true, (230091/1000000)⟩, ⟨358, true, (11129/100000)⟩, ⟨158, true, (164009/500000)⟩, ⟨156, true, (36451/100000)⟩, ⟨278, true, (164041/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [13, 66, 85, 73, 53], ⟨139, true, (62051/500000)⟩⟩, ⟨.polynomial 10, [82, 64, 79, 37, 49], ⟨149, true, (48819/500000)⟩⟩, ⟨.polynomial 41, [77, 86, 3, 89, 76, 23, 45], ⟨46, true, (24689/250000)⟩⟩, ⟨.polynomial 42, [66, 13, 71, 12, 1, 38, 52], ⟨147, true, (57289/500000)⟩⟩, ⟨.polynomial 12, [77, 94, 15, 87, 17, 83, 62], ⟨126, true, (65897/500000)⟩⟩, ⟨.polynomial 15, [15, 77, 84, 80, 85, 78, 56], ⟨456, true, (19309/100000)⟩⟩, ⟨.polynomial 43, [98, 12, 6, 85, 97, 0, 56], ⟨56, true, (42103/250000)⟩⟩, ⟨.polynomial 44, [95, 70, 18, 41, 20, 71, 53], ⟨79, true, (84771/500000)⟩⟩]
def state8 : List Endpoint := [⟨79, true, (84771/500000)⟩, ⟨56, true, (42103/250000)⟩, ⟨456, true, (19309/100000)⟩, ⟨126, true, (65897/500000)⟩, ⟨147, true, (57289/500000)⟩, ⟨46, true, (24689/250000)⟩, ⟨149, true, (48819/500000)⟩, ⟨139, true, (62051/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [98, 5, 88], ⟨24, true, (71189/250000)⟩⟩, ⟨.polynomial 46, [95, 1, 73], ⟨59, true, (177771/500000)⟩⟩, ⟨.polynomial 23, [90, 89, 4], ⟨245, true, (37909/100000)⟩⟩, ⟨.polynomial 28, [82, 7, 78], ⟨145, true, (150289/500000)⟩⟩, ⟨.polynomial 30, [23], ⟨13, true, (72267/200000)⟩⟩, ⟨.polynomial 31, [1], ⟨134, false, (349711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 94, 11, 104, 26, 96, 88], ⟨368, true, (12259/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 92, 99, 105, 15, 96, 16], ⟨146, true, (57889/250000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (57889/250000)⟩, ⟨368, true, (12259/100000)⟩, ⟨134, false, (349711/500000)⟩, ⟨13, true, (72267/200000)⟩, ⟨145, true, (150289/500000)⟩, ⟨245, true, (37909/100000)⟩, ⟨59, true, (177771/500000)⟩, ⟨24, true, (71189/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 55, 9, 103, 101, 15, 82], ⟨169, true, (1981/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [73, 2, 101, 104, 28, 90, 22], ⟨156, true, (36901/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 85, 35, 104, 108, 97, 13], ⟨267, true, (49281/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [72, 86, 36, 105, 31, 21, 22], ⟨378, true, (19659/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 59, 99, 103, 111, 7, 31], ⟨16, true, (160297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 93, 16, 104, 10, 97, 9], ⟨456, true, (483/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 94, 17, 105, 30, 24, 27], ⟨568, true, (5561/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 95, 18, 106, 30, 3, 37], ⟨678, true, (85897/500000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (85897/500000)⟩, ⟨568, true, (5561/31250)⟩, ⟨456, true, (483/2500)⟩, ⟨16, true, (160297/1000000)⟩, ⟨378, true, (19659/125000)⟩, ⟨267, true, (49281/500000)⟩, ⟨156, true, (36901/100000)⟩, ⟨169, true, (1981/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨678, true, (85897/500000)⟩, ⟨568, true, (5561/31250)⟩, ⟨456, true, (483/2500)⟩, ⟨16, true, (160297/1000000)⟩, ⟨267, true, (49281/500000)⟩, ⟨156, true, (36901/100000)⟩, ⟨169, true, (1981/20000)⟩, ⟨146, true, (57889/250000)⟩, ⟨368, true, (12259/100000)⟩, ⟨134, false, (349711/500000)⟩, ⟨13, true, (72267/200000)⟩, ⟨145, true, (150289/500000)⟩, ⟨59, true, (177771/500000)⟩, ⟨24, true, (71189/250000)⟩, ⟨147, true, (57289/500000)⟩, ⟨148, true, (144583/1000000)⟩, ⟨358, true, (22589/200000)⟩, ⟨158, true, (164009/500000)⟩, ⟨125, true, (426817/1000000)⟩, ⟨15, true, (72267/200000)⟩, ⟨279, false, (251149/500000)⟩, ⟨567, true, (102841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨257, true, (105783/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 25, 26, 29, 33, 35, 46, 49, 53, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 51, 24, 26, 10, 19, 72], ⟨17, true, (96511/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [30, 52, 56, 59, 69, 19, 66], ⟨127, true, (118521/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [31, 53, 57, 60, 9, 7, 8], ⟨167, true, (44863/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [32, 54, 58, 61, 18, 20, 52], ⟨178, true, (30051/200000)⟩⟩, ⟨.polynomial 34, [78, 75, 12], ⟨38, true, (30859/100000)⟩⟩, ⟨.polynomial 0, [78, 4, 59], ⟨15, true, (189511/500000)⟩⟩, ⟨.polynomial 1, [73, 72, 8], ⟨245, true, (237/625)⟩⟩, ⟨.polynomial 35, [32, 5, 61], ⟨125, true, (17433/40000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (17433/40000)⟩, ⟨245, true, (237/625)⟩, ⟨15, true, (189511/500000)⟩, ⟨38, true, (30859/100000)⟩, ⟨178, true, (30051/200000)⟩, ⟨167, true, (44863/250000)⟩, ⟨127, true, (118521/500000)⟩, ⟨17, true, (96511/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [74, 72, 9], ⟨258, true, (22747/62500)⟩⟩, ⟨.polynomial 37, [13, 73, 9], ⟨278, true, (90839/250000)⟩⟩, ⟨.polynomial 38, [64, 31, 7], ⟨156, true, (375293/1000000)⟩⟩, ⟨.polynomial 39, [65, 63, 7], ⟨158, true, (67251/200000)⟩⟩, ⟨.polynomial 4, [22, 28, 7, 72, 58], ⟨138, true, (236469/1000000)⟩⟩, ⟨.polynomial 40, [76, 0, 74, 73, 22], ⟨358, true, (23203/200000)⟩⟩, ⟨.polynomial 5, [76, 71, 75, 25, 49], ⟨148, true, (146851/1000000)⟩⟩, ⟨.polynomial 6, [90, 71, 27, 78, 47], ⟨45, true, (132091/500000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (132091/500000)⟩, ⟨148, true, (146851/1000000)⟩, ⟨358, true, (23203/200000)⟩, ⟨138, true, (236469/1000000)⟩, ⟨158, true, (67251/200000)⟩, ⟨156, true, (375293/1000000)⟩, ⟨278, true, (90839/250000)⟩, ⟨258, true, (22747/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [26, 27, 10, 78, 50], ⟨14, true, (158981/500000)⟩⟩, ⟨.polynomial 9, [27, 70, 89, 77, 58], ⟨139, true, (31991/250000)⟩⟩, ⟨.polynomial 10, [86, 68, 83, 32, 54], ⟨149, true, (99551/1000000)⟩⟩, ⟨.polynomial 41, [81, 90, 4, 93, 80, 22, 50], ⟨46, true, (50333/500000)⟩⟩, ⟨.polynomial 42, [70, 13, 75, 12, 1, 45, 57], ⟨147, true, (58201/500000)⟩⟩, ⟨.polynomial 12, [81, 98, 15, 91, 31, 87, 67], ⟨126, true, (34147/250000)⟩⟩, ⟨.polynomial 14, [6, 4, 78, 32, 34, 84, 56], ⟨49, true, (168039/500000)⟩⟩, ⟨.polynomial 15, [16, 82, 89, 85, 90, 83, 62], ⟨456, true, (193573/1000000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (193573/1000000)⟩, ⟨49, true, (168039/500000)⟩, ⟨126, true, (34147/250000)⟩, ⟨147, true, (58201/500000)⟩, ⟨46, true, (50333/500000)⟩, ⟨149, true, (99551/1000000)⟩, ⟨139, true, (31991/250000)⟩, ⟨14, true, (158981/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [99, 9, 10, 7, 19, 35, 33], ⟨58, true, (148441/500000)⟩⟩, ⟨.polynomial 43, [38, 14, 8, 91, 103, 1, 63], ⟨56, true, (176803/1000000)⟩⟩, ⟨.polynomial 18, [39, 80, 94, 99, 104, 84, 68], ⟨257, true, (53249/500000)⟩⟩, ⟨.polynomial 48, [13, 30, 2, 86, 22, 16, 73], ⟨168, true, (187141/1000000)⟩⟩, ⟨.polynomial 44, [103, 78, 22, 52, 38, 79, 62], ⟨79, true, (22023/125000)⟩⟩, ⟨.polynomial 49, [18, 84, 36, 80, 5, 79, 59], ⟨679, true, (132863/1000000)⟩⟩, ⟨.polynomial 45, [107, 10, 97], ⟨24, true, (143333/500000)⟩⟩, ⟨.polynomial 46, [104, 2, 82], ⟨59, true, (45273/125000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (45273/125000)⟩, ⟨24, true, (143333/500000)⟩, ⟨679, true, (132863/1000000)⟩, ⟨79, true, (22023/125000)⟩, ⟨168, true, (187141/1000000)⟩, ⟨257, true, (53249/500000)⟩, ⟨56, true, (176803/1000000)⟩, ⟨58, true, (148441/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [99, 98, 8], ⟨245, true, (379573/1000000)⟩⟩, ⟨.polynomial 24, [6, 31, 87], ⟨125, true, (21827/50000)⟩⟩, ⟨.polynomial 26, [12, 98, 6], ⟨128, true, (416729/1000000)⟩⟩, ⟨.polynomial 28, [93, 14, 89], ⟨145, true, (151201/500000)⟩⟩, ⟨.polynomial 50, [57, 87, 6], ⟨569, true, (5136/15625)⟩⟩, ⟨.polynomial 30, [31], ⟨13, true, (189511/500000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (348799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 106, 19, 116, 34, 108, 100], ⟨368, true, (15387/125000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (15387/125000)⟩, ⟨134, false, (348799/500000)⟩, ⟨13, true, (189511/500000)⟩, ⟨569, true, (5136/15625)⟩, ⟨145, true, (151201/500000)⟩, ⟨128, true, (416729/1000000)⟩, ⟨125, true, (21827/50000)⟩, ⟨245, true, (379573/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨368, true, (15387/125000)⟩, ⟨134, false, (348799/500000)⟩, ⟨13, true, (189511/500000)⟩, ⟨569, true, (5136/15625)⟩, ⟨145, true, (151201/500000)⟩, ⟨128, true, (416729/1000000)⟩, ⟨125, true, (21827/50000)⟩, ⟨245, true, (379573/1000000)⟩, ⟨59, true, (45273/125000)⟩, ⟨24, true, (143333/500000)⟩, ⟨257, true, (53249/500000)⟩, ⟨56, true, (176803/1000000)⟩, ⟨49, true, (168039/500000)⟩, ⟨126, true, (34147/250000)⟩, ⟨147, true, (58201/500000)⟩, ⟨139, true, (31991/250000)⟩, ⟨14, true, (158981/500000)⟩, ⟨148, true, (146851/1000000)⟩, ⟨358, true, (23203/200000)⟩, ⟨138, true, (236469/1000000)⟩, ⟨158, true, (67251/200000)⟩, ⟨278, true, (90839/250000)⟩, ⟨258, true, (22747/62500)⟩, ⟨15, true, (189511/500000)⟩, ⟨38, true, (30859/100000)⟩, ⟨178, true, (30051/200000)⟩, ⟨17, true, (96511/500000)⟩, ⟨279, false, (251149/500000)⟩, ⟨567, true, (102841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 18, 19, 22, 23, 25, 26, 27, 28, 30, 31, 34, 35, 36, 39, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [52, 69, 76, 82, 16, 73, 17], ⟨146, true, (118541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 34, 12, 80, 78, 16, 59], ⟨169, true, (5007/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [51, 2, 78, 81, 25, 67, 22], ⟨156, true, (188993/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 62, 29, 81, 85, 74, 16], ⟨267, true, (99249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [50, 63, 30, 82, 28, 22, 23], ⟨378, true, (2514/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 38, 76, 80, 88, 7, 28], ⟨16, true, (164733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 70, 19, 81, 28, 24, 26], ⟨568, true, (9157/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 71, 20, 82, 28, 2, 32], ⟨678, true, (183049/1000000)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (183049/1000000)⟩, ⟨568, true, (9157/50000)⟩, ⟨16, true, (164733/1000000)⟩, ⟨378, true, (2514/15625)⟩, ⟨267, true, (99249/1000000)⟩, ⟨156, true, (188993/500000)⟩, ⟨169, true, (5007/50000)⟩, ⟨146, true, (118541/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 64, 39, 40, 10, 31, 85], ⟨17, true, (99807/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [44, 65, 69, 72, 82, 15, 79], ⟨127, true, (29873/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [45, 66, 70, 73, 77, 75, 25], ⟨137, true, (270797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [46, 67, 71, 74, 10, 8, 9], ⟨167, true, (45751/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [47, 68, 72, 75, 29, 32, 66], ⟨178, true, (76177/500000)⟩⟩, ⟨.polynomial 34, [92, 89, 13], ⟨38, true, (38637/125000)⟩⟩, ⟨.polynomial 0, [92, 5, 73], ⟨15, true, (192807/500000)⟩⟩, ⟨.polynomial 35, [25, 5, 74], ⟨125, true, (219241/500000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (219241/500000)⟩, ⟨15, true, (192807/500000)⟩, ⟨38, true, (38637/125000)⟩, ⟨178, true, (76177/500000)⟩, ⟨167, true, (45751/250000)⟩, ⟨137, true, (270797/1000000)⟩, ⟨127, true, (29873/125000)⟩, ⟨17, true, (99807/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [87, 85, 9], ⟨258, true, (18457/50000)⟩⟩, ⟨.polynomial 37, [13, 86, 9], ⟨278, true, (187649/500000)⟩⟩, ⟨.polynomial 38, [77, 46, 6], ⟨156, true, (75769/200000)⟩⟩, ⟨.polynomial 39, [78, 76, 6], ⟨158, true, (169177/500000)⟩⟩, ⟨.polynomial 4, [22, 38, 6, 85, 71], ⟨138, true, (24043/100000)⟩⟩, ⟨.polynomial 40, [89, 0, 87, 86, 22], ⟨358, true, (117081/1000000)⟩⟩, ⟨.polynomial 5, [89, 84, 88, 26, 63], ⟨148, true, (147213/1000000)⟩⟩, ⟨.polynomial 6, [103, 84, 31, 91, 61], ⟨45, true, (33173/125000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (33173/125000)⟩, ⟨148, true, (147213/1000000)⟩, ⟨358, true, (117081/1000000)⟩, ⟨138, true, (24043/100000)⟩, ⟨158, true, (169177/500000)⟩, ⟨156, true, (75769/200000)⟩, ⟨278, true, (187649/500000)⟩, ⟨258, true, (18457/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [26, 28, 9, 91, 64], ⟨14, true, (328249/1000000)⟩⟩, ⟨.polynomial 51, [27, 80, 102, 14, 59], ⟨139, true, (130627/1000000)⟩⟩, ⟨.polynomial 10, [99, 81, 96, 40, 68], ⟨149, true, (99857/1000000)⟩⟩, ⟨.polynomial 52, [32, 82, 97, 14, 69], ⟨189, true, (381/4000)⟩⟩, ⟨.polynomial 41, [95, 104, 5, 107, 94, 22, 65], ⟨46, true, (1583/15625)⟩⟩, ⟨.polynomial 42, [84, 36, 89, 13, 2, 39, 72], ⟨147, true, (58461/500000)⟩⟩, ⟨.polynomial 12, [95, 112, 15, 105, 32, 101, 81], ⟨126, true, (34799/250000)⟩⟩, ⟨.polynomial 53, [92, 113, 39, 103, 43, 102, 79], ⟨269, true, (131717/1000000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (131717/1000000)⟩, ⟨126, true, (34799/250000)⟩, ⟨147, true, (58461/500000)⟩, ⟨46, true, (1583/15625)⟩, ⟨189, true, (381/4000)⟩, ⟨149, true, (99857/1000000)⟩, ⟨139, true, (130627/1000000)⟩, ⟨14, true, (328249/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨269, true, (131717/1000000)⟩, ⟨126, true, (34799/250000)⟩, ⟨147, true, (58461/500000)⟩, ⟨46, true, (1583/15625)⟩, ⟨189, true, (381/4000)⟩, ⟨139, true, (130627/1000000)⟩, ⟨14, true, (328249/1000000)⟩, ⟨45, true, (33173/125000)⟩, ⟨148, true, (147213/1000000)⟩, ⟨358, true, (117081/1000000)⟩, ⟨138, true, (24043/100000)⟩, ⟨158, true, (169177/500000)⟩, ⟨156, true, (75769/200000)⟩, ⟨278, true, (187649/500000)⟩, ⟨258, true, (18457/50000)⟩, ⟨15, true, (192807/500000)⟩, ⟨38, true, (38637/125000)⟩, ⟨178, true, (76177/500000)⟩, ⟨127, true, (29873/125000)⟩, ⟨17, true, (99807/500000)⟩, ⟨568, true, (9157/50000)⟩, ⟨146, true, (118541/500000)⟩, ⟨368, true, (15387/125000)⟩, ⟨13, true, (189511/500000)⟩, ⟨569, true, (5136/15625)⟩, ⟨245, true, (379573/1000000)⟩, ⟨59, true, (45273/125000)⟩, ⟨24, true, (143333/500000)⟩, ⟨279, false, (251149/500000)⟩, ⟨567, true, (102841/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 25, 31, 32, 34, 35, 39, 40, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [7, 5, 60, 23, 26, 66, 41], ⟨49, true, (173073/500000)⟩⟩, ⟨.polynomial 15, [26, 64, 71, 67, 72, 65, 46], ⟨456, true, (96813/500000)⟩⟩, ⟨.polynomial 54, [0, 7, 26, 68, 62, 65, 43], ⟨469, true, (226139/1000000)⟩⟩, ⟨.polynomial 18, [30, 61, 75, 80, 85, 65, 51], ⟨257, true, (21347/200000)⟩⟩, ⟨.polynomial 20, [68, 79, 19, 26, 27, 24, 56], ⟨168, true, (3001/15625)⟩⟩, ⟨.polynomial 44, [84, 60, 20, 37, 28, 61, 46], ⟨79, true, (4487/25000)⟩⟩, ⟨.polynomial 49, [18, 65, 27, 62, 4, 61, 43], ⟨679, true, (134379/1000000)⟩⟩, ⟨.polynomial 45, [88, 10, 78], ⟨24, true, (17957/62500)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (17957/62500)⟩, ⟨679, true, (134379/1000000)⟩, ⟨79, true, (4487/25000)⟩, ⟨168, true, (3001/15625)⟩, ⟨257, true, (21347/200000)⟩, ⟨469, true, (226139/1000000)⟩, ⟨456, true, (96813/500000)⟩, ⟨49, true, (173073/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [85, 2, 64], ⟨59, true, (9137/25000)⟩⟩, ⟨.polynomial 23, [80, 79, 7], ⟨245, true, (189813/500000)⟩⟩, ⟨.polynomial 55, [81, 10, 7], ⟨249, true, (56357/125000)⟩⟩, ⟨.polynomial 24, [7, 29, 69], ⟨125, true, (438719/1000000)⟩⟩, ⟨.polynomial 26, [13, 80, 7], ⟨128, true, (21213/50000)⟩⟩, ⟨.polynomial 28, [75, 15, 71], ⟨145, true, (151461/500000)⟩⟩, ⟨.polynomial 50, [43, 70, 7], ⟨569, true, (16511/50000)⟩⟩, ⟨.polynomial 30, [30], ⟨13, true, (192807/500000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (192807/500000)⟩, ⟨569, true, (16511/50000)⟩, ⟨145, true, (151461/500000)⟩, ⟨128, true, (21213/50000)⟩, ⟨125, true, (438719/1000000)⟩, ⟨249, true, (56357/125000)⟩, ⟨245, true, (189813/500000)⟩, ⟨59, true, (9137/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [2], ⟨134, false, (348539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 88, 20, 98, 33, 90, 82], ⟨368, true, (61583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 86, 93, 99, 24, 90, 26], ⟨146, true, (47831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 1, 94, 97, 34, 83, 30], ⟨156, true, (380729/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 78, 39, 97, 101, 90, 21], ⟨267, true, (99623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [68, 79, 40, 98, 37, 30, 31], ⟨378, true, (162297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 56, 92, 96, 104, 6, 37], ⟨16, true, (166387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 86, 24, 97, 37, 32, 34], ⟨568, true, (92473/500000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (92473/500000)⟩, ⟨16, true, (166387/1000000)⟩, ⟨378, true, (162297/1000000)⟩, ⟨267, true, (99623/1000000)⟩, ⟨156, true, (380729/1000000)⟩, ⟨146, true, (47831/200000)⟩, ⟨368, true, (61583/500000)⟩, ⟨134, false, (348539/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 87, 25, 98, 37, 2, 41], ⟨678, true, (46613/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 81, 57, 58, 9, 40, 101], ⟨17, true, (25259/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [62, 82, 85, 88, 98, 14, 95], ⟨127, true, (239419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 83, 86, 89, 93, 91, 32], ⟨137, true, (68099/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [64, 84, 87, 90, 36, 39, 32], ⟨178, true, (154197/1000000)⟩⟩, ⟨.polynomial 34, [107, 104, 11], ⟨38, true, (154583/500000)⟩⟩, ⟨.polynomial 0, [107, 4, 88], ⟨15, true, (48509/125000)⟩⟩, ⟨.polynomial 35, [27, 4, 89], ⟨125, true, (219577/500000)⟩⟩]
def state23 : List Endpoint := [⟨125, true, (219577/500000)⟩, ⟨15, true, (48509/125000)⟩, ⟨38, true, (154583/500000)⟩, ⟨178, true, (154197/1000000)⟩, ⟨137, true, (68099/250000)⟩, ⟨127, true, (239419/1000000)⟩, ⟨17, true, (25259/125000)⟩, ⟨678, true, (46613/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨125, true, (219577/500000)⟩, ⟨15, true, (48509/125000)⟩, ⟨38, true, (154583/500000)⟩, ⟨178, true, (154197/1000000)⟩, ⟨137, true, (68099/250000)⟩, ⟨127, true, (239419/1000000)⟩, ⟨17, true, (25259/125000)⟩, ⟨678, true, (46613/250000)⟩, ⟨568, true, (92473/500000)⟩, ⟨16, true, (166387/1000000)⟩, ⟨267, true, (99623/1000000)⟩, ⟨156, true, (380729/1000000)⟩, ⟨146, true, (47831/200000)⟩, ⟨368, true, (61583/500000)⟩, ⟨134, false, (348539/500000)⟩, ⟨13, true, (192807/500000)⟩, ⟨569, true, (16511/50000)⟩, ⟨145, true, (151461/500000)⟩, ⟨128, true, (21213/50000)⟩, ⟨249, true, (56357/125000)⟩, ⟨245, true, (189813/500000)⟩, ⟨59, true, (9137/25000)⟩, ⟨24, true, (17957/62500)⟩, ⟨257, true, (21347/200000)⟩, ⟨49, true, (173073/500000)⟩, ⟨358, true, (117081/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 28, 31, 41, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 36, [67, 65, 8], ⟨258, true, (185473/500000)⟩⟩, ⟨.polynomial 37, [11, 66, 8], ⟨278, true, (15163/40000)⟩⟩, ⟨.polynomial 4, [17, 27, 4, 63, 51], ⟨138, true, (30229/125000)⟩⟩, ⟨.polynomial 40, [67, 0, 65, 64, 17], ⟨358, true, (58719/500000)⟩⟩, ⟨.polynomial 5, [67, 62, 66, 21, 43], ⟨148, true, (36829/250000)⟩⟩, ⟨.polynomial 6, [81, 62, 26, 69, 41], ⟨45, true, (265981/1000000)⟩⟩, ⟨.polynomial 8, [21, 23, 7, 69, 44], ⟨14, true, (5188/15625)⟩⟩, ⟨.polynomial 51, [22, 59, 80, 11, 39], ⟨139, true, (132273/1000000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (132273/1000000)⟩, ⟨14, true, (5188/15625)⟩, ⟨45, true, (265981/1000000)⟩, ⟨148, true, (36829/250000)⟩, ⟨358, true, (58719/500000)⟩, ⟨138, true, (30229/125000)⟩, ⟨278, true, (15163/40000)⟩, ⟨258, true, (185473/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [26, 60, 74, 11, 48], ⟨189, true, (96819/1000000)⟩⟩, ⟨.polynomial 56, [32, 12, 7, 64, 49], ⟨578, true, (23267/250000)⟩⟩, ⟨.polynomial 57, [29, 62, 76, 66, 36], ⟨149, true, (50347/500000)⟩⟩, ⟨.polynomial 41, [74, 83, 6, 86, 73, 20, 46], ⟨46, true, (101549/1000000)⟩⟩, ⟨.polynomial 42, [64, 32, 68, 12, 1, 35, 53], ⟨147, true, (58583/500000)⟩⟩, ⟨.polynomial 12, [74, 91, 14, 84, 28, 80, 62], ⟨126, true, (17521/125000)⟩⟩, ⟨.polynomial 53, [71, 92, 35, 82, 38, 81, 60], ⟨269, true, (133519/1000000)⟩⟩, ⟨.polynomial 14, [9, 7, 72, 30, 36, 78, 53], ⟨49, true, (17527/50000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (17527/50000)⟩, ⟨269, true, (133519/1000000)⟩, ⟨126, true, (17521/125000)⟩, ⟨147, true, (58583/500000)⟩, ⟨46, true, (101549/1000000)⟩, ⟨149, true, (50347/500000)⟩, ⟨578, true, (23267/250000)⟩, ⟨189, true, (96819/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [36, 76, 83, 79, 84, 77, 58], ⟨456, true, (96817/500000)⟩⟩, ⟨.polynomial 54, [0, 9, 33, 80, 74, 77, 55], ⟨469, true, (227279/1000000)⟩⟩, ⟨.polynomial 18, [40, 73, 87, 92, 97, 77, 63], ⟨257, true, (21363/200000)⟩⟩, ⟨.polynomial 20, [80, 91, 20, 32, 34, 27, 68], ⟨168, true, (194643/1000000)⟩⟩, ⟨.polynomial 44, [96, 72, 21, 49, 35, 73, 58], ⟨79, true, (180709/1000000)⟩⟩, ⟨.polynomial 49, [32, 77, 33, 74, 4, 73, 55], ⟨679, true, (135037/1000000)⟩⟩, ⟨.polynomial 45, [100, 10, 90], ⟨24, true, (287549/1000000)⟩⟩, ⟨.polynomial 46, [97, 2, 76], ⟨59, true, (366709/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (366709/1000000)⟩, ⟨24, true, (287549/1000000)⟩, ⟨679, true, (135037/1000000)⟩, ⟨79, true, (180709/1000000)⟩, ⟨168, true, (194643/1000000)⟩, ⟨257, true, (21363/200000)⟩, ⟨469, true, (227279/1000000)⟩, ⟨456, true, (96817/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [92, 91, 7], ⟨245, true, (189817/500000)⟩⟩, ⟨.polynomial 55, [93, 10, 7], ⟨249, true, (226899/500000)⟩⟩, ⟨.polynomial 24, [7, 31, 81], ⟨125, true, (219617/500000)⟩⟩, ⟨.polynomial 26, [13, 92, 7], ⟨128, true, (427811/1000000)⟩⟩, ⟨.polynomial 28, [87, 15, 83], ⟨145, true, (151583/500000)⟩⟩, ⟨.polynomial 29, [84, 19, 32], ⟨158, true, (68053/200000)⟩⟩, ⟨.polynomial 30, [31], ⟨13, true, (48509/125000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (348417/500000)⟩⟩]
def state27 : List Endpoint := [⟨134, false, (348417/500000)⟩, ⟨13, true, (48509/125000)⟩, ⟨158, true, (68053/200000)⟩, ⟨145, true, (151583/500000)⟩, ⟨128, true, (427811/1000000)⟩, ⟨125, true, (219617/500000)⟩, ⟨249, true, (226899/500000)⟩, ⟨245, true, (189817/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 100, 20, 110, 34, 102, 94], ⟨368, true, (15397/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 98, 105, 111, 26, 102, 28], ⟨146, true, (239897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 1, 106, 109, 35, 95, 4], ⟨156, true, (95611/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [82, 2, 107, 110, 109, 65, 25], ⟨567, true, (25713/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 91, 42, 110, 114, 103, 22], ⟨267, true, (49881/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [81, 92, 43, 111, 39, 33, 34], ⟨378, true, (81381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [81, 69, 105, 109, 117, 7, 39], ⟨16, true, (167003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [81, 99, 25, 110, 14, 103, 10], ⟨456, true, (193649/1000000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (193649/1000000)⟩, ⟨16, true, (167003/1000000)⟩, ⟨378, true, (81381/500000)⟩, ⟨267, true, (49881/500000)⟩, ⟨567, true, (25713/250000)⟩, ⟨156, true, (95611/250000)⟩, ⟨146, true, (239897/1000000)⟩, ⟨368, true, (15397/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨456, true, (193649/1000000)⟩, ⟨16, true, (167003/1000000)⟩, ⟨378, true, (81381/500000)⟩, ⟨267, true, (49881/500000)⟩, ⟨567, true, (25713/250000)⟩, ⟨156, true, (95611/250000)⟩, ⟨146, true, (239897/1000000)⟩, ⟨368, true, (15397/125000)⟩, ⟨134, false, (348417/500000)⟩, ⟨13, true, (48509/125000)⟩, ⟨158, true, (68053/200000)⟩, ⟨145, true, (151583/500000)⟩, ⟨128, true, (427811/1000000)⟩, ⟨125, true, (219617/500000)⟩, ⟨249, true, (226899/500000)⟩, ⟨59, true, (366709/1000000)⟩, ⟨24, true, (287549/1000000)⟩, ⟨679, true, (135037/1000000)⟩, ⟨257, true, (21363/200000)⟩, ⟨49, true, (17527/50000)⟩, ⟨126, true, (17521/125000)⟩, ⟨189, true, (96819/1000000)⟩, ⟨139, true, (132273/1000000)⟩, ⟨148, true, (36829/250000)⟩, ⟨358, true, (58719/500000)⟩, ⟨278, true, (15163/40000)⟩, ⟨258, true, (185473/500000)⟩, ⟨15, true, (48509/125000)⟩, ⟨178, true, (154197/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 24, 26, 31, 32, 35, 36, 38, 39, 41, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [45, 63, 20, 74, 26, 24, 10], ⟨568, true, (185733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 64, 21, 75, 26, 3, 29], ⟨678, true, (18829/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 58, 34, 35, 11, 29, 78], ⟨17, true, (50747/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [39, 59, 62, 65, 75, 16, 72], ⟨127, true, (119761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [40, 60, 63, 66, 70, 68, 26], ⟨137, true, (34173/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [41, 61, 64, 67, 28, 15, 26], ⟨178, true, (155541/1000000)⟩⟩, ⟨.polynomial 34, [84, 81, 13], ⟨38, true, (38647/125000)⟩⟩, ⟨.polynomial 0, [84, 4, 65], ⟨15, true, (97247/250000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (97247/250000)⟩, ⟨38, true, (38647/125000)⟩, ⟨178, true, (155541/1000000)⟩, ⟨137, true, (34173/125000)⟩, ⟨127, true, (119761/500000)⟩, ⟨17, true, (50747/250000)⟩, ⟨678, true, (18829/100000)⟩, ⟨568, true, (185733/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 1, [79, 78, 8], ⟨245, true, (379649/1000000)⟩⟩, ⟨.polynomial 35, [27, 5, 67], ⟨125, true, (439337/1000000)⟩⟩, ⟨.polynomial 37, [13, 78, 8], ⟨278, true, (95263/250000)⟩⟩, ⟨.polynomial 58, [15, 67, 28], ⟨569, true, (330889/1000000)⟩⟩, ⟨.polynomial 4, [21, 36, 5, 76, 64], ⟨138, true, (24233/100000)⟩⟩, ⟨.polynomial 40, [80, 0, 78, 77, 21], ⟨358, true, (4703/40000)⟩⟩, ⟨.polynomial 5, [80, 75, 79, 25, 56], ⟨148, true, (36841/250000)⟩⟩, ⟨.polynomial 6, [94, 75, 30, 82, 54], ⟨45, true, (266203/1000000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (266203/1000000)⟩, ⟨148, true, (36841/250000)⟩, ⟨358, true, (4703/40000)⟩, ⟨138, true, (24233/100000)⟩, ⟨569, true, (330889/1000000)⟩, ⟨278, true, (95263/250000)⟩, ⟨125, true, (439337/1000000)⟩, ⟨245, true, (379649/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [25, 27, 8, 82, 57], ⟨14, true, (333467/1000000)⟩⟩, ⟨.polynomial 51, [26, 72, 93, 12, 52], ⟨139, true, (66483/500000)⟩⟩, ⟨.polynomial 52, [30, 73, 87, 12, 61], ⟨189, true, (48819/500000)⟩⟩, ⟨.polynomial 56, [37, 13, 8, 77, 62], ⟨578, true, (93679/1000000)⟩⟩, ⟨.polynomial 57, [34, 75, 89, 79, 49], ⟨149, true, (101239/1000000)⟩⟩, ⟨.polynomial 41, [87, 96, 6, 99, 86, 22, 59], ⟨46, true, (101639/1000000)⟩⟩, ⟨.polynomial 42, [77, 13, 81, 12, 1, 40, 66], ⟨147, true, (117281/1000000)⟩⟩, ⟨.polynomial 12, [87, 104, 15, 97, 32, 93, 75], ⟨126, true, (14053/100000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (14053/100000)⟩, ⟨147, true, (117281/1000000)⟩, ⟨46, true, (101639/1000000)⟩, ⟨149, true, (101239/1000000)⟩, ⟨578, true, (93679/1000000)⟩, ⟨189, true, (48819/500000)⟩, ⟨139, true, (66483/500000)⟩, ⟨14, true, (333467/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 53, [84, 105, 39, 95, 43, 94, 73], ⟨269, true, (134277/1000000)⟩⟩, ⟨.polynomial 14, [9, 7, 85, 34, 40, 91, 66], ⟨49, true, (352203/1000000)⟩⟩, ⟨.polynomial 54, [26, 8, 14, 92, 86, 89, 67], ⟨469, true, (3559/15625)⟩⟩, ⟨.polynomial 18, [43, 85, 99, 104, 109, 89, 75], ⟨257, true, (26711/250000)⟩⟩, ⟨.polynomial 20, [92, 103, 20, 35, 37, 27, 80], ⟨168, true, (24457/125000)⟩⟩, ⟨.polynomial 44, [108, 84, 21, 61, 38, 85, 70], ⟨79, true, (11323/62500)⟩⟩, ⟨.polynomial 49, [35, 89, 36, 86, 30, 85, 67], ⟨679, true, (135447/1000000)⟩⟩, ⟨.polynomial 45, [112, 9, 102], ⟨24, true, (287639/1000000)⟩⟩]
def state32 : List Endpoint := [⟨24, true, (287639/1000000)⟩, ⟨679, true, (135447/1000000)⟩, ⟨79, true, (11323/62500)⟩, ⟨168, true, (24457/125000)⟩, ⟨257, true, (26711/250000)⟩, ⟨469, true, (3559/15625)⟩, ⟨49, true, (352203/1000000)⟩, ⟨269, true, (134277/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨24, true, (287639/1000000)⟩, ⟨679, true, (135447/1000000)⟩, ⟨79, true, (11323/62500)⟩, ⟨168, true, (24457/125000)⟩, ⟨257, true, (26711/250000)⟩, ⟨469, true, (3559/15625)⟩, ⟨49, true, (352203/1000000)⟩, ⟨269, true, (134277/1000000)⟩, ⟨126, true, (14053/100000)⟩, ⟨147, true, (117281/1000000)⟩, ⟨46, true, (101639/1000000)⟩, ⟨578, true, (93679/1000000)⟩, ⟨189, true, (48819/500000)⟩, ⟨139, true, (66483/500000)⟩, ⟨14, true, (333467/1000000)⟩, ⟨148, true, (36841/250000)⟩, ⟨358, true, (4703/40000)⟩, ⟨138, true, (24233/100000)⟩, ⟨278, true, (95263/250000)⟩, ⟨245, true, (379649/1000000)⟩, ⟨15, true, (97247/250000)⟩, ⟨38, true, (38647/125000)⟩, ⟨178, true, (155541/1000000)⟩, ⟨127, true, (119761/500000)⟩, ⟨17, true, (50747/250000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 28, 29, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [73, 2, 52], ⟨59, true, (5737/15625)⟩⟩, ⟨.polynomial 55, [68, 8, 6], ⟨249, true, (455053/1000000)⟩⟩, ⟨.polynomial 24, [6, 25, 56], ⟨125, true, (219683/500000)⟩⟩, ⟨.polynomial 26, [11, 67, 6], ⟨128, true, (214593/500000)⟩⟩, ⟨.polynomial 28, [62, 13, 58], ⟨145, true, (303281/1000000)⟩⟩, ⟨.polynomial 29, [59, 16, 27], ⟨158, true, (17111/50000)⟩⟩, ⟨.polynomial 30, [26], ⟨13, true, (97247/250000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (696719/1000000)⟩⟩]
def state33 : List Endpoint := [⟨134, false, (696719/1000000)⟩, ⟨13, true, (97247/250000)⟩, ⟨158, true, (17111/50000)⟩, ⟨145, true, (303281/1000000)⟩, ⟨128, true, (214593/500000)⟩, ⟨125, true, (219683/500000)⟩, ⟨249, true, (455053/1000000)⟩, ⟨59, true, (5737/15625)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 75, 18, 85, 29, 77, 69], ⟨368, true, (123177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 73, 80, 86, 23, 77, 24], ⟨146, true, (48037/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 1, 81, 84, 30, 70, 4], ⟨156, true, (191923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [57, 2, 82, 85, 84, 40, 22], ⟨567, true, (102953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [55, 66, 36, 85, 89, 78, 20], ⟨267, true, (49907/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [56, 67, 37, 86, 34, 29, 30], ⟨378, true, (162933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 44, 80, 84, 92, 7, 34], ⟨16, true, (167233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 74, 23, 85, 34, 78, 10], ⟨456, true, (193667/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (193667/1000000)⟩, ⟨16, true, (167233/1000000)⟩, ⟨378, true, (162933/1000000)⟩, ⟨267, true, (49907/500000)⟩, ⟨567, true, (102953/1000000)⟩, ⟨156, true, (191923/500000)⟩, ⟨146, true, (48037/200000)⟩, ⟨368, true, (123177/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 75, 24, 86, 34, 2, 38], ⟨678, true, (7579/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 69, 45, 46, 10, 37, 89], ⟨17, true, (203329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [50, 70, 73, 76, 86, 15, 83], ⟨127, true, (239549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [51, 71, 74, 77, 81, 79, 32], ⟨137, true, (1369/5000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [52, 72, 75, 78, 35, 14, 32], ⟨178, true, (156433/1000000)⟩⟩, ⟨.polynomial 34, [95, 92, 12], ⟨38, true, (309177/1000000)⟩⟩, ⟨.polynomial 0, [95, 4, 76], ⟨15, true, (389329/1000000)⟩⟩, ⟨.polynomial 1, [90, 89, 7], ⟨245, true, (379667/1000000)⟩⟩]
def state35 : List Endpoint := [⟨245, true, (379667/1000000)⟩, ⟨15, true, (389329/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨178, true, (156433/1000000)⟩, ⟨137, true, (1369/5000)⟩, ⟨127, true, (239549/1000000)⟩, ⟨17, true, (203329/1000000)⟩, ⟨678, true, (7579/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [28, 5, 78], ⟨125, true, (439393/1000000)⟩⟩, ⟨.polynomial 37, [12, 89, 8], ⟨278, true, (382289/1000000)⟩⟩, ⟨.polynomial 58, [14, 78, 27], ⟨569, true, (1657/5000)⟩⟩, ⟨.polynomial 4, [20, 43, 5, 87, 75], ⟨138, true, (242517/1000000)⟩⟩, ⟨.polynomial 40, [91, 0, 89, 88, 20], ⟨358, true, (11763/100000)⟩⟩, ⟨.polynomial 5, [91, 86, 90, 24, 67], ⟨148, true, (147387/1000000)⟩⟩, ⟨.polynomial 6, [105, 86, 29, 93, 65], ⟨45, true, (133143/500000)⟩⟩, ⟨.polynomial 8, [24, 26, 8, 93, 68], ⟨14, true, (83503/250000)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (83503/250000)⟩, ⟨45, true, (133143/500000)⟩, ⟨148, true, (147387/1000000)⟩, ⟨358, true, (11763/100000)⟩, ⟨138, true, (242517/1000000)⟩, ⟨569, true, (1657/5000)⟩, ⟨278, true, (382289/1000000)⟩, ⟨125, true, (439393/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨14, true, (83503/250000)⟩, ⟨45, true, (133143/500000)⟩, ⟨148, true, (147387/1000000)⟩, ⟨358, true, (11763/100000)⟩, ⟨138, true, (242517/1000000)⟩, ⟨569, true, (1657/5000)⟩, ⟨278, true, (382289/1000000)⟩, ⟨125, true, (439393/1000000)⟩, ⟨245, true, (379667/1000000)⟩, ⟨15, true, (389329/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨178, true, (156433/1000000)⟩, ⟨137, true, (1369/5000)⟩, ⟨127, true, (239549/1000000)⟩, ⟨17, true, (203329/1000000)⟩, ⟨456, true, (193667/1000000)⟩, ⟨16, true, (167233/1000000)⟩, ⟨156, true, (191923/500000)⟩, ⟨146, true, (48037/200000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨13, true, (97247/250000)⟩, ⟨128, true, (214593/500000)⟩, ⟨249, true, (455053/1000000)⟩, ⟨59, true, (5737/15625)⟩, ⟨24, true, (287639/1000000)⟩, ⟨257, true, (26711/250000)⟩, ⟨49, true, (352203/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 22, 23, 25, 28, 30, 31, 32, 36, 38, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [20, 52, 72, 12, 33], ⟨139, true, (66617/500000)⟩⟩, ⟨.polynomial 52, [22, 53, 67, 12, 42], ⟨189, true, (49009/500000)⟩⟩, ⟨.polynomial 56, [27, 13, 8, 57, 43], ⟨578, true, (47033/500000)⟩⟩, ⟨.polynomial 57, [25, 55, 69, 59, 30], ⟨149, true, (101471/1000000)⟩⟩, ⟨.polynomial 41, [67, 75, 6, 78, 66, 20, 40], ⟨46, true, (101673/1000000)⟩⟩, ⟨.polynomial 42, [57, 13, 61, 12, 1, 30, 47], ⟨147, true, (117327/1000000)⟩⟩, ⟨.polynomial 12, [67, 83, 15, 76, 26, 73, 56], ⟨126, true, (70333/500000)⟩⟩, ⟨.polynomial 53, [64, 84, 30, 75, 33, 74, 54], ⟨269, true, (134563/1000000)⟩⟩]
def state37 : List Endpoint := [⟨269, true, (134563/1000000)⟩, ⟨126, true, (70333/500000)⟩, ⟨147, true, (117327/1000000)⟩, ⟨46, true, (101673/1000000)⟩, ⟨149, true, (101471/1000000)⟩, ⟨578, true, (47033/500000)⟩, ⟨189, true, (49009/500000)⟩, ⟨139, true, (66617/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 14, [9, 7, 65, 28, 31, 71, 47], ⟨49, true, (352827/1000000)⟩⟩, ⟨.polynomial 54, [24, 8, 14, 72, 66, 69, 48], ⟨469, true, (114049/500000)⟩⟩, ⟨.polynomial 18, [34, 65, 79, 83, 88, 69, 56], ⟨257, true, (13357/125000)⟩⟩, ⟨.polynomial 44, [86, 63, 20, 41, 31, 64, 50], ⟨79, true, (90669/500000)⟩⟩, ⟨.polynomial 49, [29, 68, 30, 65, 27, 64, 47], ⟨679, true, (135731/1000000)⟩⟩, ⟨.polynomial 45, [90, 8, 81], ⟨24, true, (287673/1000000)⟩⟩, ⟨.polynomial 46, [87, 2, 67], ⟨59, true, (183669/500000)⟩⟩, ⟨.polynomial 55, [83, 7, 5], ⟨249, true, (455661/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (455661/1000000)⟩, ⟨59, true, (183669/500000)⟩, ⟨24, true, (287673/1000000)⟩, ⟨679, true, (135731/1000000)⟩, ⟨79, true, (90669/500000)⟩, ⟨257, true, (13357/125000)⟩, ⟨469, true, (114049/500000)⟩, ⟨49, true, (352827/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [5, 29, 71], ⟨125, true, (87881/200000)⟩⟩, ⟨.polynomial 28, [76, 11, 72], ⟨145, true, (303327/1000000)⟩⟩, ⟨.polynomial 29, [73, 15, 29], ⟨158, true, (343499/1000000)⟩⟩, ⟨.polynomial 30, [28], ⟨13, true, (389329/1000000)⟩⟩, ⟨.polynomial 31, [2], ⟨134, false, (696673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 86, 92, 98, 21, 90, 23], ⟨146, true, (240297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [70, 41, 93, 96, 31, 83, 3], ⟨156, true, (384707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [71, 42, 94, 97, 96, 54, 20], ⟨567, true, (51509/500000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (51509/500000)⟩, ⟨156, true, (384707/1000000)⟩, ⟨146, true, (240297/1000000)⟩, ⟨134, false, (696673/1000000)⟩, ⟨13, true, (389329/1000000)⟩, ⟨158, true, (343499/1000000)⟩, ⟨145, true, (303327/1000000)⟩, ⟨125, true, (87881/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 38, 97, 101, 91, 17], ⟨267, true, (49917/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [70, 80, 39, 98, 35, 28, 29], ⟨378, true, (162999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [70, 58, 93, 96, 104, 6, 35], ⟨16, true, (83659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [70, 87, 20, 97, 35, 91, 9], ⟨456, true, (48419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 88, 21, 98, 34, 2, 39], ⟨678, true, (190239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 82, 59, 60, 9, 38, 101], ⟨17, true, (3179/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [64, 83, 86, 89, 99, 13, 96], ⟨127, true, (59889/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [65, 84, 87, 90, 94, 92, 30], ⟨137, true, (273961/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (273961/1000000)⟩, ⟨127, true, (59889/250000)⟩, ⟨17, true, (3179/15625)⟩, ⟨678, true, (190239/1000000)⟩, ⟨456, true, (48419/250000)⟩, ⟨16, true, (83659/500000)⟩, ⟨378, true, (162999/1000000)⟩, ⟨267, true, (49917/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨137, true, (273961/1000000)⟩, ⟨127, true, (59889/250000)⟩, ⟨17, true, (3179/15625)⟩, ⟨678, true, (190239/1000000)⟩, ⟨456, true, (48419/250000)⟩, ⟨16, true, (83659/500000)⟩, ⟨267, true, (49917/500000)⟩, ⟨567, true, (51509/500000)⟩, ⟨156, true, (384707/1000000)⟩, ⟨146, true, (240297/1000000)⟩, ⟨134, false, (696673/1000000)⟩, ⟨13, true, (389329/1000000)⟩, ⟨158, true, (343499/1000000)⟩, ⟨145, true, (303327/1000000)⟩, ⟨249, true, (455661/1000000)⟩, ⟨59, true, (183669/500000)⟩, ⟨24, true, (287673/1000000)⟩, ⟨679, true, (135731/1000000)⟩, ⟨257, true, (13357/125000)⟩, ⟨49, true, (352827/1000000)⟩, ⟨189, true, (49009/500000)⟩, ⟨148, true, (147387/1000000)⟩, ⟨358, true, (11763/100000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 30, 34, 35, 42, 51, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [32, 50, 53, 56, 21, 12, 20], ⟨178, true, (156921/1000000)⟩⟩, ⟨.polynomial 0, [71, 3, 53], ⟨15, true, (24341/62500)⟩⟩, ⟨.polynomial 1, [67, 66, 6], ⟨245, true, (94919/250000)⟩⟩, ⟨.polynomial 35, [21, 4, 55], ⟨125, true, (109853/250000)⟩⟩, ⟨.polynomial 37, [10, 66, 7], ⟨278, true, (383073/1000000)⟩⟩, ⟨.polynomial 58, [12, 55, 22], ⟨569, true, (331749/1000000)⟩⟩, ⟨.polynomial 4, [17, 28, 29, 64, 54], ⟨138, true, (60647/250000)⟩⟩, ⟨.polynomial 40, [68, 0, 66, 65, 17], ⟨358, true, (29413/250000)⟩⟩]
def state41 : List Endpoint := [⟨358, true, (29413/250000)⟩, ⟨138, true, (60647/250000)⟩, ⟨569, true, (331749/1000000)⟩, ⟨278, true, (383073/1000000)⟩, ⟨125, true, (109853/250000)⟩, ⟨245, true, (94919/250000)⟩, ⟨15, true, (24341/62500)⟩, ⟨178, true, (156921/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 5, [68, 63, 67, 21, 46], ⟨148, true, (36849/250000)⟩⟩, ⟨.polynomial 6, [81, 63, 24, 70, 44], ⟨45, true, (266317/1000000)⟩⟩, ⟨.polynomial 51, [21, 59, 79, 10, 41], ⟨139, true, (26667/200000)⟩⟩, ⟨.polynomial 56, [29, 10, 6, 63, 50], ⟨578, true, (47147/500000)⟩⟩, ⟨.polynomial 57, [26, 61, 75, 65, 37], ⟨149, true, (6349/62500)⟩⟩, ⟨.polynomial 41, [73, 81, 4, 84, 72, 18, 47], ⟨46, true, (50843/500000)⟩⟩, ⟨.polynomial 42, [63, 11, 67, 10, 1, 32, 54], ⟨147, true, (117349/1000000)⟩⟩, ⟨.polynomial 12, [73, 89, 13, 82, 26, 79, 63], ⟨126, true, (35179/250000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (35179/250000)⟩, ⟨147, true, (117349/1000000)⟩, ⟨46, true, (50843/500000)⟩, ⟨149, true, (6349/62500)⟩, ⟨578, true, (47147/500000)⟩, ⟨139, true, (26667/200000)⟩, ⟨45, true, (266317/1000000)⟩, ⟨148, true, (36849/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [70, 90, 31, 81, 35, 80, 61], ⟨269, true, (13467/100000)⟩⟩, ⟨.polynomial 14, [7, 6, 71, 28, 32, 77, 54], ⟨49, true, (353059/1000000)⟩⟩, ⟨.polynomial 54, [22, 7, 12, 78, 72, 75, 55], ⟨469, true, (228299/1000000)⟩⟩, ⟨.polynomial 18, [35, 71, 85, 89, 94, 75, 63], ⟨257, true, (5343/50000)⟩⟩, ⟨.polynomial 44, [92, 69, 18, 48, 31, 70, 57], ⟨79, true, (90701/500000)⟩⟩, ⟨.polynomial 49, [29, 74, 30, 71, 25, 70, 54], ⟨679, true, (67947/500000)⟩⟩, ⟨.polynomial 45, [96, 8, 87], ⟨24, true, (143843/500000)⟩⟩, ⟨.polynomial 46, [93, 2, 73], ⟨59, true, (183701/500000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (183701/500000)⟩, ⟨24, true, (143843/500000)⟩, ⟨679, true, (67947/500000)⟩, ⟨79, true, (90701/500000)⟩, ⟨257, true, (5343/50000)⟩, ⟨469, true, (228299/1000000)⟩, ⟨49, true, (353059/1000000)⟩, ⟨269, true, (13467/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨59, true, (183701/500000)⟩, ⟨24, true, (143843/500000)⟩, ⟨679, true, (67947/500000)⟩, ⟨257, true, (5343/50000)⟩, ⟨469, true, (228299/1000000)⟩, ⟨49, true, (353059/1000000)⟩, ⟨269, true, (13467/100000)⟩, ⟨126, true, (35179/250000)⟩, ⟨147, true, (117349/1000000)⟩, ⟨578, true, (47147/500000)⟩, ⟨139, true, (26667/200000)⟩, ⟨358, true, (29413/250000)⟩, ⟨245, true, (94919/250000)⟩, ⟨15, true, (24341/62500)⟩, ⟨127, true, (59889/250000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨17, false, (231319/500000)⟩, ⟨459, false, (465523752401/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 16, 21, 22, 25, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [54, 6, 4], ⟨249, true, (455969/1000000)⟩⟩, ⟨.polynomial 24, [4, 15, 43], ⟨125, true, (54927/125000)⟩⟩, ⟨.polynomial 28, [48, 10, 44], ⟨145, true, (303349/1000000)⟩⟩, ⟨.polynomial 30, [16], ⟨13, true, (24341/62500)⟩⟩, ⟨.polynomial 31, [1], ⟨134, false, (696651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [41, 21, 62, 65, 64, 26, 14], ⟨567, true, (20611/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [37, 53, 13, 62, 18, 57, 3], ⟨456, true, (193681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [33, 47, 27, 28, 3, 20, 65], ⟨17, true, (12719/62500)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (12719/62500)⟩, ⟨456, true, (193681/1000000)⟩, ⟨567, true, (20611/200000)⟩, ⟨134, false, (696651/1000000)⟩, ⟨13, true, (24341/62500)⟩, ⟨145, true, (303349/1000000)⟩, ⟨125, true, (54927/125000)⟩, ⟨249, true, (455969/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [32, 48, 51, 54, 63, 6, 60], ⟨127, true, (239559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [33, 49, 52, 55, 59, 57, 19], ⟨137, true, (137011/500000)⟩⟩, ⟨.polynomial 0, [69, 2, 52], ⟨15, true, (6086/15625)⟩⟩, ⟨.polynomial 1, [65, 64, 4], ⟨245, true, (379681/1000000)⟩⟩, ⟨.polynomial 35, [15, 3, 54], ⟨125, true, (439419/1000000)⟩⟩, ⟨.polynomial 58, [7, 53, 15], ⟨569, true, (331949/1000000)⟩⟩, ⟨.polynomial 4, [10, 25, 29, 62, 52], ⟨138, true, (48523/200000)⟩⟩, ⟨.polynomial 40, [66, 0, 64, 63, 10], ⟨358, true, (117661/1000000)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (117661/1000000)⟩, ⟨138, true, (48523/200000)⟩, ⟨569, true, (331949/1000000)⟩, ⟨125, true, (439419/1000000)⟩, ⟨245, true, (379681/1000000)⟩, ⟨15, true, (6086/15625)⟩, ⟨137, true, (137011/500000)⟩, ⟨127, true, (239559/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 5, [66, 61, 65, 13, 45], ⟨148, true, (737/5000)⟩⟩, ⟨.polynomial 8, [13, 14, 6, 67, 45], ⟨14, true, (41787/125000)⟩⟩, ⟨.polynomial 51, [14, 57, 76, 8, 41], ⟨139, true, (133373/1000000)⟩⟩, ⟨.polynomial 57, [18, 58, 71, 62, 36], ⟨149, true, (101641/1000000)⟩⟩, ⟨.polynomial 42, [59, 8, 63, 7, 0, 23, 50], ⟨147, true, (117359/1000000)⟩⟩, ⟨.polynomial 12, [69, 84, 10, 77, 17, 74, 59], ⟨126, true, (28147/200000)⟩⟩, ⟨.polynomial 53, [66, 85, 22, 76, 27, 75, 57], ⟨269, true, (134709/1000000)⟩⟩, ⟨.polynomial 54, [16, 4, 9, 73, 67, 70, 51], ⟨469, true, (22841/100000)⟩⟩]
def state46 : List Endpoint := [⟨469, true, (22841/100000)⟩, ⟨269, true, (134709/1000000)⟩, ⟨126, true, (28147/200000)⟩, ⟨147, true, (117359/1000000)⟩, ⟨149, true, (101641/1000000)⟩, ⟨139, true, (133373/1000000)⟩, ⟨14, true, (41787/125000)⟩, ⟨148, true, (737/5000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [85, 7, 8, 6, 39, 21, 19], ⟨58, true, (151737/500000)⟩⟩, ⟨.polynomial 18, [26, 67, 80, 84, 89, 71, 59], ⟨257, true, (106861/1000000)⟩⟩, ⟨.polynomial 55, [80, 3, 2], ⟨249, true, (456119/1000000)⟩⟩, ⟨.polynomial 24, [1, 18, 69], ⟨125, true, (21971/50000)⟩⟩, ⟨.polynomial 28, [74, 7, 70], ⟨145, true, (303359/1000000)⟩⟩, ⟨.polynomial 30, [18], ⟨13, true, (6086/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [62, 52, 83, 86, 94, 0, 19], ⟨16, true, (83681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [62, 78, 9, 87, 19, 82, 2], ⟨456, true, (193683/1000000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (193683/1000000)⟩, ⟨16, true, (83681/500000)⟩, ⟨13, true, (6086/15625)⟩, ⟨145, true, (303359/1000000)⟩, ⟨125, true, (21971/50000)⟩, ⟨249, true, (456119/1000000)⟩, ⟨257, true, (106861/1000000)⟩, ⟨58, true, (151737/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨456, true, (193683/1000000)⟩, ⟨16, true, (83681/500000)⟩, ⟨13, true, (6086/15625)⟩, ⟨145, true, (303359/1000000)⟩, ⟨125, true, (21971/50000)⟩, ⟨249, true, (456119/1000000)⟩, ⟨257, true, (106861/1000000)⟩, ⟨58, true, (151737/500000)⟩, ⟨15, true, (6086/15625)⟩, ⟨38, true, (309177/1000000)⟩, ⟨279, false, (251149/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨259, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 21, 47, 49, 50, 51, 52, 53, 57, 58, 59, 60, 61, 62, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [16, 25, 13, 14, 2, 8, 42], ⟨17, true, (101761/500000)⟩⟩, ⟨.polynomial 0, [44, 0, 28], ⟨15, true, (194761/500000)⟩⟩, ⟨.polynomial 1, [40, 39, 2], ⟨245, true, (379683/1000000)⟩⟩, ⟨.polynomial 5, [38, 33, 37, 6, 22], ⟨148, true, (73701/500000)⟩⟩, ⟨.polynomial 59, [13, 34, 11, 38, 21], ⟨48, true, (15191/125000)⟩⟩, ⟨.polynomial 57, [10, 29, 41, 33, 15], ⟨149, true, (25417/250000)⟩⟩, ⟨.polynomial 42, [30, 3, 34, 10, 0, 12, 26], ⟨147, true, (29341/250000)⟩⟩, ⟨.polynomial 12, [40, 54, 5, 47, 9, 44, 30], ⟨126, true, (70371/500000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (70371/500000)⟩, ⟨147, true, (29341/250000)⟩, ⟨149, true, (25417/250000)⟩, ⟨48, true, (15191/125000)⟩, ⟨148, true, (73701/500000)⟩, ⟨245, true, (379683/1000000)⟩, ⟨15, true, (194761/500000)⟩, ⟨17, true, (101761/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [53, 32, 6, 21, 10, 33, 26], ⟨79, true, (90717/500000)⟩⟩, ⟨.polynomial 60, [6, 33, 13, 37, 48, 34, 24], ⟨279, true, (107837/500000)⟩⟩, ⟨.polynomial 46, [53, 1, 35], ⟨59, true, (183717/500000)⟩⟩, ⟨.polynomial 61, [51, 3, 43], ⟨123, true, (163371/500000)⟩⟩, ⟨.polynomial 28, [43, 5, 39], ⟨145, true, (75841/250000)⟩⟩, ⟨.polynomial 30, [11], ⟨13, true, (194761/500000)⟩⟩, ⟨.polynomial 31, [1], ⟨134, false, (174159/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [37, 47, 16, 59, 10, 49, 11], ⟨468, true, (10489/100000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (10489/100000)⟩, ⟨134, false, (174159/250000)⟩, ⟨13, true, (194761/500000)⟩, ⟨145, true, (75841/250000)⟩, ⟨123, true, (163371/500000)⟩, ⟨59, true, (183717/500000)⟩, ⟨279, true, (107837/500000)⟩, ⟨79, true, (90717/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨468, true, (10489/100000)⟩, ⟨134, false, (174159/250000)⟩, ⟨13, true, (194761/500000)⟩, ⟨123, true, (163371/500000)⟩, ⟨59, true, (183717/500000)⟩, ⟨279, true, (107837/500000)⟩, ⟨126, true, (70371/500000)⟩, ⟨147, true, (29341/250000)⟩, ⟨15, true, (194761/500000)⟩, ⟨17, true, (101761/500000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨359, true, (214379/500000)⟩, ⟨379, true, (45861/250000)⟩, ⟨357, true, (76157/500000)⟩, ⟨359, false, (11588/15625)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 8, 9, 14, 15, 25, 27, 28, 29, 30, 32, 37, 41, 42, 43, 44, 45, 48, 50, 53, 56, 57, 58, 59, 60, 62, 63, 64, 65] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [16, 19, 9, 28, 31, 24, 6], ⟨267, true, (19969/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [16, 18, 14, 15, 3, 9, 28], ⟨17, true, (25441/125000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (25441/125000)⟩, ⟨267, true, (19969/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-194761/500000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-183717/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-163371/500000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((174159/250000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-214379/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((721/1000),[]), (1,[3, 12])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-10489/100000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-25441/125000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-107837/500000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-19969/200000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-29341/250000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor17 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor18 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-309177/1000000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor38 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-45861/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (194761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((194761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (183717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((183717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (163371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((163371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (174159/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((174159/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (214379/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((214379/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (10489/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((10489/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (25441/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((25441/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (107837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((107837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (19969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((19969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (29341/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((29341/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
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
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨38, true, (309177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((309177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (45861/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((45861/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((143441/1000000),(11553/31250)), ((32701/250000),(411481/1000000)), ((278249/500000),(153619/200000)), ((454821/1000000),(80769/125000)), ((278249/500000),(153619/200000)), ((631673/1000000),(34177/40000)), ((58529/200000),(264187/500000)), ((41191/250000),(80633/250000)), ((13797/40000),(545607/1000000)), ((148999/200000),(848623/1000000)), ((856759/1000000),1), ((245127/1000000),(218229/500000)), ((32701/250000),(170161/500000)), ((808821/1000000),1)]

def box0 : Box := [((125391/1000000),(424687/1000000)), ((124121/1000000),(492167/1000000)), ((531167/1000000),(865753/1000000)), ((42471/100000),(135243/200000)), ((544233/1000000),(865753/1000000)), ((575313/1000000),(874609/1000000)), ((134077/500000),(635299/1000000)), ((125391/1000000),(441669/1000000)), ((210527/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((366149/500000),1), ((21631/125000),(31657/55000)), ((124121/1000000),(87399/200000)), ((710457/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(424687/1000000)⟩, ⟨0,5,true,(575313/1000000)⟩, ⟨1,4,true,(544233/1000000)⟩, ⟨1,12,false,(445641/1000000)⟩, ⟨2,1,false,(492167/1000000)⟩, ⟨3,3,false,(401861/500000)⟩, ⟨4,12,false,(87399/200000)⟩, ⟨5,3,false,(135243/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125391/1000000),(424687/1000000)), ((124121/1000000),(492167/1000000)), ((531167/1000000),(865753/1000000)), ((42471/100000),(135243/200000)), ((544233/1000000),(865753/1000000)), ((575313/1000000),(874609/1000000)), ((269799/1000000),(635299/1000000)), ((125391/1000000),(400431/1000000)), ((67959/200000),(635299/1000000)), ((596999/1000000),(874609/1000000)), ((366149/500000),1), ((21631/125000),(532893/1000000)), ((124121/1000000),(87399/200000)), ((37181/50000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(37181/50000)⟩, ⟨7,11,false,(532893/1000000)⟩, ⟨8,8,true,(271653/1000000)⟩, ⟨9,8,true,(67959/200000)⟩, ⟨10,6,true,(269201/1000000)⟩, ⟨11,9,true,(596999/1000000)⟩, ⟨12,7,false,(400431/1000000)⟩, ⟨13,6,true,(269799/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125391/1000000),(424687/1000000)), ((124121/1000000),(11247/25000)), ((544233/1000000),(815171/1000000)), ((42471/100000),(135243/200000)), ((544233/1000000),(815171/1000000)), ((575313/1000000),(874609/1000000)), ((269799/1000000),(635299/1000000)), ((125391/1000000),(400431/1000000)), ((67959/200000),(635299/1000000)), ((663677/1000000),(874609/1000000)), ((211/250),1), ((21631/125000),(118041/250000)), ((124121/1000000),(87399/200000)), ((37181/50000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(663677/1000000)⟩, ⟨15,2,true,(544233/1000000)⟩, ⟨16,1,false,(11247/25000)⟩, ⟨17,10,true,(740619/1000000)⟩, ⟨18,10,true,(211/250)⟩, ⟨19,2,false,(815171/1000000)⟩, ⟨19,11,false,(118041/250000)⟩, ⟨20,4,false,(815171/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((843/6250),(424687/1000000)), ((63651/500000),(11247/25000)), ((544233/1000000),(815171/1000000)), ((106367/250000),(135243/200000)), ((544233/1000000),(815171/1000000)), ((575313/1000000),(865423/1000000)), ((269799/1000000),(301481/500000)), ((125391/1000000),(400431/1000000)), ((67959/200000),(635299/1000000)), ((663677/1000000),(874609/1000000)), ((211/250),1), ((212443/1000000),(118041/250000)), ((12567/100000),(87399/200000)), ((37181/50000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(865423/1000000)⟩, ⟨22,12,true,(12567/100000)⟩, ⟨23,1,true,(12567/100000)⟩, ⟨24,6,false,(301481/500000)⟩, ⟨25,3,true,(106367/250000)⟩, ⟨26,0,true,(843/6250)⟩, ⟨27,1,true,(63651/500000)⟩, ⟨28,11,true,(212443/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((843/6250),(387583/1000000)), ((63651/500000),(21881/50000)), ((544233/1000000),(799471/1000000)), ((106367/250000),(135243/200000)), ((55039/100000),(815171/1000000)), ((7659/12500),(865423/1000000)), ((269799/1000000),(301481/500000)), ((125391/1000000),(400431/1000000)), ((67959/200000),(635299/1000000)), ((663677/1000000),(874609/1000000)), ((211/250),1), ((212443/1000000),(118041/250000)), ((63651/500000),(386413/1000000)), ((37181/50000),1)]
def cutGroup4 : List Cut := [⟨0,0,false,(387583/1000000)⟩, ⟨0,5,true,(7659/12500)⟩, ⟨1,4,true,(55039/100000)⟩, ⟨1,12,false,(390451/1000000)⟩, ⟨29,12,true,(63651/500000)⟩, ⟨2,1,false,(21881/50000)⟩, ⟨30,2,false,(799471/1000000)⟩, ⟨4,12,false,(386413/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((843/6250),(387583/1000000)), ((63651/500000),(21881/50000)), ((544233/1000000),(799471/1000000)), ((106367/250000),(663289/1000000)), ((55039/100000),(815171/1000000)), ((7659/12500),(1081/1250)), ((277261/1000000),(282013/500000)), ((69179/500000),(400431/1000000)), ((5359/15625),(635299/1000000)), ((663677/1000000),(1081/1250)), ((211/250),1), ((212443/1000000),(118041/250000)), ((63651/500000),(386413/1000000)), ((393643/500000),1)]
def cutGroup5 : List Cut := [⟨5,3,false,(663289/1000000)⟩, ⟨6,5,false,(1081/1250)⟩, ⟨6,13,true,(393643/500000)⟩, ⟨31,7,true,(69179/500000)⟩, ⟨32,6,false,(282013/500000)⟩, ⟨33,9,false,(1081/1250)⟩, ⟨9,8,true,(5359/15625)⟩, ⟨10,6,true,(277261/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((843/6250),(387583/1000000)), ((63651/500000),(21881/50000)), ((55039/100000),(799471/1000000)), ((53283/125000),(663289/1000000)), ((55039/100000),(799471/1000000)), ((7659/12500),(1081/1250)), ((71581/250000),(282013/500000)), ((156049/1000000),(342289/1000000)), ((5359/15625),(290139/500000)), ((706049/1000000),(1081/1250)), ((211/250),1), ((212443/1000000),(118041/250000)), ((63651/500000),(386413/1000000)), ((393643/500000),1)]
def cutGroup6 : List Cut := [⟨34,8,false,(290139/500000)⟩, ⟨35,7,true,(156049/1000000)⟩, ⟨12,7,false,(342289/1000000)⟩, ⟨13,6,true,(71581/250000)⟩, ⟨14,9,true,(706049/1000000)⟩, ⟨15,2,true,(55039/100000)⟩, ⟨15,4,false,(799471/1000000)⟩, ⟨16,3,true,(53283/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((69179/500000),(387583/1000000)), ((16099/125000),(21881/50000)), ((55039/100000),(396861/500000)), ((426993/1000000),(663289/1000000)), ((55039/100000),(396861/500000)), ((7659/12500),(860449/1000000)), ((71581/250000),(282013/500000)), ((156049/1000000),(342289/1000000)), ((5359/15625),(290139/500000)), ((706049/1000000),(1081/1250)), ((211/250),1), ((212443/1000000),(114111/250000)), ((16099/125000),(386413/1000000)), ((393643/500000),1)]
def cutGroup7 : List Cut := [⟨36,0,true,(69179/500000)⟩, ⟨19,2,false,(396861/500000)⟩, ⟨19,11,false,(114111/250000)⟩, ⟨20,4,false,(396861/500000)⟩, ⟨21,5,false,(860449/1000000)⟩, ⟨22,12,true,(16099/125000)⟩, ⟨23,1,true,(16099/125000)⟩, ⟨25,3,true,(426993/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((3523/25000),(11553/31250)), ((129251/1000000),(21881/50000)), ((55039/100000),(396861/500000)), ((426993/1000000),(663289/1000000)), ((278249/500000),(396861/500000)), ((631673/1000000),(860449/1000000)), ((71581/250000),(282013/500000)), ((156049/1000000),(342289/1000000)), ((5359/15625),(290139/500000)), ((706049/1000000),(1081/1250)), ((211/250),1), ((245127/1000000),(114111/250000)), ((16099/125000),(5719/15625)), ((393643/500000),1)]
def cutGroup8 : List Cut := [⟨26,0,true,(17483/125000)⟩, ⟨37,0,true,(3523/25000)⟩, ⟨27,1,true,(129251/1000000)⟩, ⟨28,11,true,(245127/1000000)⟩, ⟨0,0,false,(11553/31250)⟩, ⟨0,5,true,(631673/1000000)⟩, ⟨1,4,true,(278249/500000)⟩, ⟨1,12,false,(5719/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3523/25000),(11553/31250)), ((129251/1000000),(103497/250000)), ((55039/100000),(777599/1000000)), ((112993/250000),(80769/125000)), ((278249/500000),(396861/500000)), ((631673/1000000),(860449/1000000)), ((71581/250000),(282013/500000)), ((156049/1000000),(342289/1000000)), ((5359/15625),(290139/500000)), ((706049/1000000),(1081/1250)), ((856759/1000000),1), ((245127/1000000),(114111/250000)), ((129251/1000000),(36469/100000)), ((393643/500000),1)]
def cutGroup9 : List Cut := [⟨29,12,true,(129251/1000000)⟩, ⟨2,1,false,(103497/250000)⟩, ⟨30,2,false,(777599/1000000)⟩, ⟨30,3,true,(112993/250000)⟩, ⟨30,10,true,(856759/1000000)⟩, ⟨4,12,false,(91241/250000)⟩, ⟨5,3,false,(80769/125000)⟩, ⟨5,12,false,(36469/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3523/25000),(11553/31250)), ((129251/1000000),(103497/250000)), ((55039/100000),(777599/1000000)), ((112993/250000),(80769/125000)), ((278249/500000),(396861/500000)), ((631673/1000000),(21501/25000)), ((57313/200000),(264187/500000)), ((156049/1000000),(342289/1000000)), ((13797/40000),(545607/1000000)), ((706049/1000000),(848623/1000000)), ((856759/1000000),1), ((245127/1000000),(114111/250000)), ((129251/1000000),(36469/100000)), ((808821/1000000),1)]
def cutGroup10 : List Cut := [⟨6,5,false,(21501/25000)⟩, ⟨6,13,true,(808821/1000000)⟩, ⟨32,6,false,(264187/500000)⟩, ⟨33,9,false,(21501/25000)⟩, ⟨38,9,false,(848623/1000000)⟩, ⟨9,8,true,(13797/40000)⟩, ⟨10,6,true,(57313/200000)⟩, ⟨34,8,false,(545607/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((3523/25000),(11553/31250)), ((129251/1000000),(411481/1000000)), ((278249/500000),(777599/1000000)), ((112993/250000),(80769/125000)), ((278249/500000),(777599/1000000)), ((631673/1000000),(21501/25000)), ((58529/200000),(264187/500000)), ((41191/250000),(80633/250000)), ((13797/40000),(545607/1000000)), ((148999/200000),(848623/1000000)), ((856759/1000000),1), ((245127/1000000),(114111/250000)), ((129251/1000000),(170161/500000)), ((808821/1000000),1)]
def cutGroup11 : List Cut := [⟨35,7,true,(41191/250000)⟩, ⟨12,7,false,(80633/250000)⟩, ⟨13,1,false,(411481/1000000)⟩, ⟨13,6,true,(58529/200000)⟩, ⟨39,12,false,(170161/500000)⟩, ⟨14,9,true,(148999/200000)⟩, ⟨15,2,true,(278249/500000)⟩, ⟨15,4,false,(777599/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨36,0,true,(143441/1000000)⟩, ⟨19,2,false,(153619/200000)⟩, ⟨19,3,true,(454821/1000000)⟩, ⟨19,11,false,(218229/500000)⟩, ⟨20,4,false,(153619/200000)⟩, ⟨21,5,false,(34177/40000)⟩, ⟨22,12,true,(32701/250000)⟩, ⟨23,1,true,(32701/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-168185267851/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-28057833901/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-66885761399/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-285114981407/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((11524203869/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-351777929253/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-232702780413/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((5264781/97656250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-136594758951/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-26962125169/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-127111873471/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-97579937267/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-51590145319/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-12123695563/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1389490699/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-25783221483/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨379, false, (72173366729/200000000000)⟩, ⟨138, false, (310913600217/500000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨358, false, (221751/500000)⟩, ⟨135, false, (153619/200000)⟩, ⟨345, false, (221751/500000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨249, false, (217299/250000)⟩, ⟨124, false, (206795514627/250000000000)⟩, ⟨245, false, (337790714613/500000000000)⟩, ⟨123, false, (21780694507/40000000000)⟩, ⟨235, false, (637291/1000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨59, false, (545877341669/1000000000000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨45, false, (17081916319/25000000000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨13, false, (13652581387/25000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨34, false, (14551011783/25000000000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨24, false, (60431548917/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (357320490991/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (60483253237/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (278249/500000)⟩, ⟨349, true, (191064888819/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (273960280123/1000000000000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (232702780413/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (139725440547/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (353503718511/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (244369533173/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10448988217/25000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨34, true, (7918083681/25000000000)⟩, ⟨29, true, (26449255521/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95932986527/500000000000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (262704567519/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((262704567519/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (66523104987/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((66523104987/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (97943259021/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((97943259021/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (25208306847/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((25208306847/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (72173366729/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((72173366729/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (310913600217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((310913600217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (637291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((637291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (221751/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((221751/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (153619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((153619/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (221751/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((221751/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (199938311133/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((199938311133/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (637291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((637291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (382423453431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((382423453431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (14323618339/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((14323618339/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (217299/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((217299/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (206795514627/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((206795514627/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (337790714613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((337790714613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (21780694507/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((21780694507/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (637291/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((637291/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (88873/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((88873/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (545877341669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((545877341669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (199992736093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((199992736093/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (13652581387/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((13652581387/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (88873/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((88873/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (17081916319/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((17081916319/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (42097555839/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((42097555839/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (13652581387/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((13652581387/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (153619/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((153619/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (14551011783/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((14551011783/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (198583647261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((198583647261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (60431548917/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((60431548917/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (357320490991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-357320490991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (60483253237/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-60483253237/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (278249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-278249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (191064888819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-191064888819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (273960280123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-273960280123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (24791693153/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-24791693153/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (46381/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-46381/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (232702780413/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-232702780413/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (139725440547/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-139725440547/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (353503718511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-353503718511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (244369533173/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-244369533173/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10448988217/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10448988217/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (278249/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-278249/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7918083681/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7918083681/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (26449255521/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-26449255521/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (95932986527/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-95932986527/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (-1,[357, 479]), (1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(1,[457, 789]), (-1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,3,4,1,7⟩
def clause : Clause := [[(-1,[349, 179]), (-1,[139, 479]), (1,[379, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(-1,[36, 248]), (1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(-1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 5 1 7 8
def clause : Clause := [[(-1,[157, 489]), (1,[178, 459]), (-1,[578, 149]), (-1,[158, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (-1,[127, 479]), (1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 9 2 5 1 7
def clause : Clause := [[(-1,[125, 479]), (-1,[157, 249]), (1,[127, 459]), (-1,[257, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 7 0 3 1 8
def clause : Clause := [[(-1,[13, 578]), (-1,[138, 57]), (1,[18, 357]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (1,[145, 79]), (-1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (1,[137, 579]), (-1,[379, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (-1,[19, 279]), (1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,3,4,5,8⟩
def clause : Clause := [[(1,[349, 589]), (-1,[359, 489]), (-1,[389, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (1,[359, 47]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 8 2 1 7 9
def clause : Clause := [[(1,[127, 89]), (-1,[179, 28]), (-1,[279, 18]), (-1,[129, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 0 8 3 4 5 9
def clause : Clause := [[(-1,[345, 89]), (-1,[459, 38]), (-1,[359, 48]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 4 9 0 3 5 8
def clause : Clause := [[(-1,[35, 489]), (-1,[358, 49]), (1,[58, 349]), (-1,[38, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 9 3 5 1 7
def clause : Clause := [[(-1,[135, 479]), (-1,[157, 349]), (1,[137, 459]), (-1,[357, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (0,3,5,8)
def clause : Clause := [[(1,[35]), (-1,[58]), (-1,[38]), (1,[358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 63, 35], ⟨17, false, (45013/125000)⟩⟩, ⟨.polynomial 1, [21, 64, 33], ⟨79, false, (179939/500000)⟩⟩, ⟨.polynomial 2, [56, 55, 42], ⟨245, true, (427933/1000000)⟩⟩, ⟨.polynomial 3, [55, 54, 38], ⟨125, true, (209351/500000)⟩⟩, ⟨.polynomial 4, [6, 40, 36], ⟨457, false, (102887/500000)⟩⟩, ⟨.polynomial 5, [73, 67, 71, 69, 32], ⟨18, true, (27887/100000)⟩⟩, ⟨.polynomial 6, [75, 66, 73, 68, 31], ⟨56, true, (230909/1000000)⟩⟩, ⟨.polynomial 7, [75, 67, 74, 1, 32], ⟨16, true, (61621/500000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (61621/500000)⟩, ⟨56, true, (230909/1000000)⟩, ⟨18, true, (27887/100000)⟩, ⟨457, false, (102887/500000)⟩, ⟨125, true, (209351/500000)⟩, ⟨245, true, (427933/1000000)⟩, ⟨79, false, (179939/500000)⟩, ⟨17, false, (45013/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 50, 75, 55, 34], ⟨346, true, (17297/125000)⟩⟩, ⟨.polynomial 9, [78, 51, 76, 52, 35], ⟨356, true, (9477/50000)⟩⟩, ⟨.polynomial 10, [68, 55, 66, 57, 15], ⟨234, true, (115883/1000000)⟩⟩, ⟨.polynomial 11, [0, 50, 8, 56, 20], ⟨248, true, (22807/200000)⟩⟩, ⟨.polynomial 12, [59, 51, 57, 53, 21], ⟨148, true, (81239/500000)⟩⟩, ⟨.polynomial 13, [58, 51, 57, 52, 22], ⟨489, true, (27727/200000)⟩⟩, ⟨.polynomial 14, [83, 49, 77, 57, 36], ⟨357, true, (9477/50000)⟩⟩, ⟨.polynomial 15, [80, 50, 78, 56, 10], ⟨15, true, (19687/62500)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (19687/62500)⟩, ⟨357, true, (9477/50000)⟩, ⟨489, true, (27727/200000)⟩, ⟨148, true, (81239/500000)⟩, ⟨248, true, (22807/200000)⟩, ⟨234, true, (115883/1000000)⟩, ⟨356, true, (9477/50000)⟩, ⟨346, true, (17297/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 48, 79, 54, 11], ⟨59, true, (19687/62500)⟩⟩, ⟨.polynomial 17, [80, 51, 79, 52, 39], ⟨578, true, (144081/1000000)⟩⟩, ⟨.polynomial 18, [86, 59, 2, 65, 26], ⟨14, true, (304681/1000000)⟩⟩, ⟨.polynomial 19, [87, 52, 80, 62, 41], ⟨139, true, (142283/1000000)⟩⟩, ⟨.polynomial 20, [66, 52, 5, 56, 24], ⟨457, true, (119449/1000000)⟩⟩, ⟨.polynomial 21, [58, 53, 57, 3, 16], ⟨789, true, (107149/1000000)⟩⟩, ⟨.polynomial 22, [83, 0, 81, 53, 20], ⟨189, true, (59521/500000)⟩⟩, ⟨.polynomial 23, [67, 54, 3, 59, 27], ⟨149, true, (135147/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (135147/1000000)⟩, ⟨189, true, (59521/500000)⟩, ⟨789, true, (107149/1000000)⟩, ⟨457, true, (119449/1000000)⟩, ⟨139, true, (142283/1000000)⟩, ⟨14, true, (304681/1000000)⟩, ⟨578, true, (144081/1000000)⟩, ⟨59, true, (19687/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 84, 11, 91, 69, 16, 29], ⟨46, true, (14611/125000)⟩⟩, ⟨.polynomial 25, [92, 13, 85, 14, 91, 79, 55], ⟨368, true, (48949/500000)⟩⟩, ⟨.polynomial 26, [5, 76, 58, 81, 62, 22, 28], ⟨127, true, (13021/50000)⟩⟩, ⟨.polynomial 27, [70, 99, 11, 84, 95, 80, 54], ⟨126, true, (139299/1000000)⟩⟩, ⟨.polynomial 28, [59, 76, 64, 71, 4, 13, 34], ⟨147, true, (77623/500000)⟩⟩, ⟨.polynomial 29, [94, 9, 67, 97, 12, 76, 37], ⟨49, true, (76421/200000)⟩⟩, ⟨.polynomial 30, [27, 72, 83, 77, 84, 73, 47], ⟨456, true, (252819/1000000)⟩⟩, ⟨.polynomial 31, [10, 11, 63, 78, 67, 74, 33], ⟨137, true, (146593/500000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (146593/500000)⟩, ⟨456, true, (252819/1000000)⟩, ⟨49, true, (76421/200000)⟩, ⟨147, true, (77623/500000)⟩, ⟨126, true, (139299/1000000)⟩, ⟨127, true, (13021/50000)⟩, ⟨368, true, (48949/500000)⟩, ⟨46, true, (14611/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 68, 67, 2, 95, 8, 34], ⟨17, true, (4939/25000)⟩⟩, ⟨.polynomial 33, [68, 19, 15, 9, 67, 69, 35], ⟨178, true, (167433/1000000)⟩⟩, ⟨.polynomial 34, [109, 69, 89, 97, 107, 13, 57], ⟨257, true, (5009/40000)⟩⟩, ⟨.polynomial 35, [32, 66, 31, 71, 90, 67, 38], ⟨279, true, (259269/1000000)⟩⟩, ⟨.polynomial 36, [84, 67, 79, 72, 83, 68, 39], ⟨379, true, (118447/500000)⟩⟩, ⟨.polynomial 37, [109, 12, 91], ⟨24, true, (37861/125000)⟩⟩, ⟨.polynomial 38, [105, 13, 29], ⟨34, true, (43533/125000)⟩⟩, ⟨.polynomial 39, [106, 99, 13], ⟨38, true, (141949/500000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (141949/500000)⟩, ⟨34, true, (43533/125000)⟩, ⟨24, true, (37861/125000)⟩, ⟨379, true, (118447/500000)⟩, ⟨279, true, (259269/1000000)⟩, ⟨257, true, (5009/40000)⟩, ⟨178, true, (167433/1000000)⟩, ⟨17, true, (4939/25000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (141949/500000)⟩, ⟨34, true, (43533/125000)⟩, ⟨24, true, (37861/125000)⟩, ⟨379, true, (118447/500000)⟩, ⟨279, true, (259269/1000000)⟩, ⟨257, true, (5009/40000)⟩, ⟨178, true, (167433/1000000)⟩, ⟨17, true, (4939/25000)⟩, ⟨137, true, (146593/500000)⟩, ⟨456, true, (252819/1000000)⟩, ⟨147, true, (77623/500000)⟩, ⟨126, true, (139299/1000000)⟩, ⟨127, true, (13021/50000)⟩, ⟨46, true, (14611/125000)⟩, ⟨189, true, (59521/500000)⟩, ⟨457, true, (119449/1000000)⟩, ⟨139, true, (142283/1000000)⟩, ⟨14, true, (304681/1000000)⟩, ⟨578, true, (144081/1000000)⟩, ⟨357, true, (9477/50000)⟩, ⟨148, true, (81239/500000)⟩, ⟨356, true, (9477/50000)⟩, ⟨56, true, (230909/1000000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨138, false, (310913600217/500000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨358, false, (221751/500000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨249, false, (217299/250000)⟩, ⟨124, false, (206795514627/250000000000)⟩, ⟨245, false, (337790714613/500000000000)⟩, ⟨123, false, (21780694507/40000000000)⟩, ⟨235, false, (637291/1000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨59, false, (545877341669/1000000000000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨45, false, (17081916319/25000000000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨13, false, (13652581387/25000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨34, false, (14551011783/25000000000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨24, false, (60431548917/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (191064888819/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (139725440547/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (244369533173/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10448988217/25000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨29, true, (26449255521/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (95932986527/500000000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 19, 20, 21, 22, 25, 27, 30, 33, 35, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 79, 82, 84, 85, 87, 88, 89, 90, 93, 94, 95, 96, 97, 100, 101, 102, 103, 105, 107, 109, 111, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 7, 57], ⟨15, true, (9589/25000)⟩⟩, ⟨.polynomial 41, [69, 68, 10], ⟨245, true, (438819/1000000)⟩⟩, ⟨.polynomial 42, [7, 14, 59], ⟨125, true, (95729/200000)⟩⟩, ⟨.polynomial 43, [8, 7, 58], ⟨259, true, (238747/500000)⟩⟩, ⟨.polynomial 44, [23, 12, 61], ⟨135, true, (287863/500000)⟩⟩, ⟨.polynomial 45, [20, 15, 62], ⟨145, true, (73539/200000)⟩⟩, ⟨.polynomial 46, [63, 24, 12], ⟨158, true, (202257/500000)⟩⟩, ⟨.polynomial 47, [6], ⟨13, true, (9589/25000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (9589/25000)⟩, ⟨158, true, (202257/500000)⟩, ⟨145, true, (73539/200000)⟩, ⟨135, true, (287863/500000)⟩, ⟨259, true, (238747/500000)⟩, ⟨125, true, (95729/200000)⟩, ⟨245, true, (438819/1000000)⟩, ⟨15, true, (9589/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [2], ⟨134, false, (126461/200000)⟩⟩, ⟨.polynomial 49, [4], ⟨345, false, (212137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 78, 23, 90, 10, 80, 72], ⟨368, true, (64861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 76, 83, 91, 28, 80, 31], ⟨146, true, (288601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [62, 33, 34, 89, 4, 11], ⟨16, true, (40437/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [62, 73, 0, 90, 14, 76], ⟨346, true, (143747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [63, 74, 1, 91, 92, 9], ⟨356, true, (96407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [63, 4, 87, 92, 14, 10, 8], ⟨156, true, (430641/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (430641/1000000)⟩, ⟨356, true, (96407/500000)⟩, ⟨346, true, (143747/1000000)⟩, ⟨16, true, (40437/250000)⟩, ⟨146, true, (288601/1000000)⟩, ⟨368, true, (64861/500000)⟩, ⟨345, false, (212137/500000)⟩, ⟨134, false, (126461/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [64, 5, 88, 93, 91, 35, 34], ⟨567, true, (125611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [65, 6, 89, 94, 90, 33, 31], ⟨169, true, (2741/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [63, 75, 25, 93, 61, 91], ⟨79, false, (344117/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 76, 26, 94, 21, 17, 88], ⟨247, true, (395661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [65, 77, 27, 95, 101, 56], ⟨127, false, (14263/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 78, 28, 96, 101, 88, 32], ⟨267, true, (25221/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [67, 79, 29, 97, 101, 56, 88], ⟨279, false, (386379/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [68, 80, 30, 98, 24, 87, 86], ⟨347, true, (296667/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (296667/1000000)⟩, ⟨279, false, (386379/1000000)⟩, ⟨267, true, (25221/250000)⟩, ⟨127, false, (14263/31250)⟩, ⟨247, true, (395661/1000000)⟩, ⟨79, false, (344117/1000000)⟩, ⟨169, true, (2741/25000)⟩, ⟨567, true, (125611/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [69, 81, 31, 99, 102, 19], ⟨357, true, (96407/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [70, 82, 32, 100, 17, 57], ⟨137, false, (441167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [71, 83, 33, 101, 102, 20], ⟨457, true, (66897/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [72, 84, 34, 102, 101, 20], ⟨578, true, (76059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 13, 95, 99, 109, 20, 27], ⟨16, true, (88901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [69, 89, 40, 100, 27, 93, 23], ⟨456, true, (72609/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 90, 41, 101, 10, 6, 40], ⟨467, true, (46497/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [70, 1, 98, 99, 100, 28], ⟨126, true, (142827/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (142827/1000000)⟩, ⟨467, true, (46497/200000)⟩, ⟨456, true, (72609/250000)⟩, ⟨16, true, (88901/500000)⟩, ⟨578, true, (76059/500000)⟩, ⟨457, true, (66897/500000)⟩, ⟨137, false, (441167/1000000)⟩, ⟨357, true, (96407/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [71, 2, 99, 100, 70, 26], ⟨146, false, (137207/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,4, true⟩, [69, 90, 45, 38, 35, 80, 79], ⟨47, false, (569253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 89, 37, 9, 26, 33, 107], ⟨17, true, (15213/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [62, 90, 93, 8, 37, 117, 114], ⟨27, true, (86507/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,4, true⟩, [63, 91, 94, 9, 75, 73], ⟨247, false, (77113/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [64, 92, 95, 10, 106, 34, 103], ⟨127, true, (147571/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,5, true⟩, [65, 93, 96, 11, 102, 68], ⟨357, false, (139839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [66, 94, 97, 12, 102, 34, 55], ⟨137, true, (329101/1000000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (329101/1000000)⟩, ⟨357, false, (139839/500000)⟩, ⟨127, true, (147571/500000)⟩, ⟨247, false, (77113/125000)⟩, ⟨27, true, (86507/500000)⟩, ⟨17, true, (15213/62500)⟩, ⟨47, false, (569253/1000000)⟩, ⟨146, false, (137207/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [67, 95, 98, 13, 28, 24, 22], ⟨167, true, (114161/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [68, 96, 99, 14, 61, 34, 55], ⟨178, true, (98559/500000)⟩⟩, ⟨.polynomial 50, [119, 55, 28], ⟨34, true, (70727/200000)⟩⟩, ⟨.polynomial 51, [120, 115, 32], ⟨38, true, (157861/500000)⟩⟩, ⟨.polynomial 0, [119, 9, 101], ⟨15, true, (13419/31250)⟩⟩, ⟨.polynomial 52, [116, 112, 30], ⟨235, true, (189407/500000)⟩⟩, ⟨.polynomial 53, [117, 14, 106], ⟨123, true, (328827/1000000)⟩⟩, ⟨.polynomial 2, [115, 114, 17], ⟨245, true, (119109/250000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (119109/250000)⟩, ⟨123, true, (328827/1000000)⟩, ⟨235, true, (189407/500000)⟩, ⟨15, true, (13419/31250)⟩, ⟨38, true, (157861/500000)⟩, ⟨34, true, (70727/200000)⟩, ⟨178, true, (98559/500000)⟩, ⟨167, true, (114161/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨245, true, (119109/250000)⟩, ⟨123, true, (328827/1000000)⟩, ⟨235, true, (189407/500000)⟩, ⟨15, true, (13419/31250)⟩, ⟨38, true, (157861/500000)⟩, ⟨34, true, (70727/200000)⟩, ⟨178, true, (98559/500000)⟩, ⟨167, true, (114161/500000)⟩, ⟨137, true, (329101/1000000)⟩, ⟨357, false, (139839/500000)⟩, ⟨127, true, (147571/500000)⟩, ⟨247, false, (77113/125000)⟩, ⟨27, true, (86507/500000)⟩, ⟨47, false, (569253/1000000)⟩, ⟨146, false, (137207/250000)⟩, ⟨467, true, (46497/200000)⟩, ⟨456, true, (72609/250000)⟩, ⟨16, true, (88901/500000)⟩, ⟨578, true, (76059/500000)⟩, ⟨457, true, (66897/500000)⟩, ⟨137, false, (441167/1000000)⟩, ⟨357, true, (96407/500000)⟩, ⟨347, true, (296667/1000000)⟩, ⟨279, false, (386379/1000000)⟩, ⟨267, true, (25221/250000)⟩, ⟨127, false, (14263/31250)⟩, ⟨79, false, (344117/1000000)⟩, ⟨567, true, (125611/1000000)⟩, ⟨368, true, (64861/500000)⟩, ⟨345, false, (212137/500000)⟩, ⟨134, false, (126461/200000)⟩, ⟨13, true, (9589/25000)⟩, ⟨259, true, (238747/500000)⟩, ⟨24, true, (37861/125000)⟩, ⟨379, true, (118447/500000)⟩, ⟨257, true, (5009/40000)⟩, ⟨147, true, (77623/500000)⟩, ⟨46, true, (14611/125000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨138, false, (310913600217/500000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨358, false, (221751/500000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨124, false, (206795514627/250000000000)⟩, ⟨123, false, (21780694507/40000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨45, false, (17081916319/25000000000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨13, false, (13652581387/25000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨34, false, (14551011783/25000000000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨24, false, (60431548917/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (191064888819/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (139725440547/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (244369533173/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10448988217/25000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 37, 38, 39, 40, 44, 50, 51, 53, 58, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [77, 24, 15], ⟨247, true, (426369/1000000)⟩⟩, ⟨.polynomial 3, [36, 11, 69], ⟨125, true, (513367/1000000)⟩⟩, ⟨.polynomial 55, [23, 10, 70], ⟨135, true, (122983/200000)⟩⟩, ⟨.polynomial 56, [24, 37, 69], ⟨359, true, (130677/250000)⟩⟩, ⟨.polynomial 57, [23, 40, 72], ⟨145, true, (9551/25000)⟩⟩, ⟨.polynomial 4, [24, 74, 71], ⟨459, true, (159897/500000)⟩⟩, ⟨.polynomial 58, [74, 33, 13], ⟨156, true, (446933/1000000)⟩⟩, ⟨.polynomial 59, [75, 25, 13], ⟨158, true, (110559/250000)⟩⟩]
def state11 : List Endpoint := [⟨158, true, (110559/250000)⟩, ⟨156, true, (446933/1000000)⟩, ⟨459, true, (159897/500000)⟩, ⟨145, true, (9551/25000)⟩, ⟨359, true, (130677/250000)⟩, ⟨135, true, (122983/200000)⟩, ⟨125, true, (513367/1000000)⟩, ⟨247, true, (426369/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [41, 6, 97, 8, 60], ⟨25, true, (30193/125000)⟩⟩, ⟨.polynomial 61, [96, 82, 13, 84, 71], ⟨358, true, (214713/1000000)⟩⟩, ⟨.polynomial 8, [15, 81, 96, 84, 70], ⟨346, true, (72331/500000)⟩⟩, ⟨.polynomial 62, [42, 1, 15, 8, 72], ⟨138, true, (179989/500000)⟩⟩, ⟨.polynomial 63, [14, 85, 91, 87, 58], ⟨234, true, (2001/15625)⟩⟩, ⟨.polynomial 64, [88, 1, 86, 10, 43], ⟨358, true, (55617/250000)⟩⟩, ⟨.polynomial 65, [19, 84, 99, 87, 43], ⟨48, true, (169131/1000000)⟩⟩, ⟨.polynomial 11, [2, 85, 15, 88, 44], ⟨248, true, (26501/200000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (26501/200000)⟩, ⟨48, true, (169131/1000000)⟩, ⟨358, true, (55617/250000)⟩, ⟨234, true, (2001/15625)⟩, ⟨138, true, (179989/500000)⟩, ⟨346, true, (72331/500000)⟩, ⟨358, true, (214713/1000000)⟩, ⟨25, true, (30193/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [90, 86, 89, 11, 45], ⟨148, true, (48107/250000)⟩⟩, ⟨.polynomial 13, [90, 11, 89, 87, 46], ⟨489, true, (7693/50000)⟩⟩, ⟨.polynomial 66, [9, 86, 102, 16, 74], ⟨257, true, (128559/1000000)⟩⟩, ⟨.polynomial 14, [106, 87, 103, 16, 75], ⟨357, true, (3117/15625)⟩⟩, ⟨.polynomial 17, [104, 12, 103, 88, 76], ⟨578, true, (79271/500000)⟩⟩, ⟨.polynomial 67, [110, 88, 103, 19, 77], ⟨129, true, (51631/500000)⟩⟩, ⟨.polynomial 18, [53, 17, 25, 96, 69], ⟨14, true, (58497/125000)⟩⟩, ⟨.polynomial 68, [54, 15, 26, 11, 70], ⟨18, true, (84417/200000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (84417/200000)⟩, ⟨14, true, (58497/125000)⟩, ⟨129, true, (51631/500000)⟩, ⟨578, true, (79271/500000)⟩, ⟨357, true, (3117/15625)⟩, ⟨257, true, (128559/1000000)⟩, ⟨489, true, (7693/50000)⟩, ⟨148, true, (48107/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [55, 89, 106, 32, 63], ⟨139, true, (3681/20000)⟩⟩, ⟨.polynomial 70, [1, 90, 107, 31, 64], ⟨189, true, (79957/500000)⟩⟩, ⟨.polynomial 71, [100, 19, 97, 21, 73], ⟨146, true, (20923/62500)⟩⟩, ⟨.polynomial 72, [101, 92, 2, 63, 47], ⟨149, true, (16929/100000)⟩⟩, ⟨.polynomial 73, [27, 93, 38, 97, 51], ⟨147, true, (34733/200000)⟩⟩, ⟨.polynomial 74, [51, 97, 9, 0, 49], ⟨457, true, (141067/1000000)⟩⟩, ⟨.polynomial 75, [95, 117, 64, 33, 5, 114, 50], ⟨59, true, (38669/100000)⟩⟩, ⟨.polynomial 76, [106, 48, 26, 117, 28, 68, 61], ⟨56, true, (117537/500000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (117537/500000)⟩, ⟨59, true, (38669/100000)⟩, ⟨457, true, (141067/1000000)⟩, ⟨147, true, (34733/200000)⟩, ⟨149, true, (16929/100000)⟩, ⟨146, true, (20923/62500)⟩, ⟨189, true, (79957/500000)⟩, ⟨139, true, (3681/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [106, 113, 15, 118, 105, 49, 76], ⟨46, true, (129527/1000000)⟩⟩, ⟨.polynomial 77, [100, 119, 8, 1, 29, 50, 80], ⟨69, true, (188587/1000000)⟩⟩, ⟨.polynomial 78, [109, 10, 29, 38, 31, 19, 64], ⟨58, true, (510043/1000000)⟩⟩, ⟨.polynomial 79, [100, 35, 104, 33, 7, 16, 84], ⟨147, true, (5581/31250)⟩⟩, ⟨.polynomial 80, [31, 124, 39, 113, 13, 112, 94], ⟨126, true, (8707/50000)⟩⟩, ⟨.polynomial 81, [20, 117, 25, 114, 110, 0, 67], ⟨268, true, (106861/1000000)⟩⟩, ⟨.polynomial 29, [123, 13, 32, 69, 7, 112, 85], ⟨49, true, (509467/1000000)⟩⟩, ⟨.polynomial 82, [39, 14, 33, 40, 71, 113, 86], ⟨249, true, (559309/1000000)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (559309/1000000)⟩, ⟨49, true, (509467/1000000)⟩, ⟨268, true, (106861/1000000)⟩, ⟨126, true, (8707/50000)⟩, ⟨147, true, (5581/31250)⟩, ⟨58, true, (510043/1000000)⟩, ⟨69, true, (188587/1000000)⟩, ⟨46, true, (129527/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨249, true, (559309/1000000)⟩, ⟨49, true, (509467/1000000)⟩, ⟨268, true, (106861/1000000)⟩, ⟨126, true, (8707/50000)⟩, ⟨147, true, (5581/31250)⟩, ⟨58, true, (510043/1000000)⟩, ⟨69, true, (188587/1000000)⟩, ⟨46, true, (129527/1000000)⟩, ⟨59, true, (38669/100000)⟩, ⟨457, true, (141067/1000000)⟩, ⟨149, true, (16929/100000)⟩, ⟨146, true, (20923/62500)⟩, ⟨189, true, (79957/500000)⟩, ⟨139, true, (3681/20000)⟩, ⟨14, true, (58497/125000)⟩, ⟨129, true, (51631/500000)⟩, ⟨578, true, (79271/500000)⟩, ⟨357, true, (3117/15625)⟩, ⟨257, true, (128559/1000000)⟩, ⟨489, true, (7693/50000)⟩, ⟨148, true, (48107/250000)⟩, ⟨248, true, (26501/200000)⟩, ⟨48, true, (169131/1000000)⟩, ⟨358, true, (55617/250000)⟩, ⟨138, true, (179989/500000)⟩, ⟨346, true, (72331/500000)⟩, ⟨158, true, (110559/250000)⟩, ⟨156, true, (446933/1000000)⟩, ⟨145, true, (9551/25000)⟩, ⟨135, true, (122983/200000)⟩, ⟨125, true, (513367/1000000)⟩, ⟨245, true, (119109/250000)⟩, ⟨15, true, (13419/31250)⟩, ⟨38, true, (157861/500000)⟩, ⟨34, true, (70727/200000)⟩, ⟨357, false, (139839/500000)⟩, ⟨247, false, (77113/125000)⟩, ⟨27, true, (86507/500000)⟩, ⟨47, false, (569253/1000000)⟩, ⟨146, false, (137207/250000)⟩, ⟨456, true, (72609/250000)⟩, ⟨137, false, (441167/1000000)⟩, ⟨279, false, (386379/1000000)⟩, ⟨127, false, (14263/31250)⟩, ⟨79, false, (344117/1000000)⟩, ⟨368, true, (64861/500000)⟩, ⟨134, false, (126461/200000)⟩, ⟨13, true, (9589/25000)⟩, ⟨24, true, (37861/125000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨124, false, (206795514627/250000000000)⟩, ⟨123, false, (21780694507/40000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨13, false, (13652581387/25000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨24, false, (60431548917/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (139725440547/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 35, 37, 38, 40, 43, 44, 45, 49, 51, 52, 53, 54, 56, 60, 63, 65, 66, 68, 70, 71, 73, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 127, 128, 129] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [9, 13, 73, 80, 76, 29, 53], ⟨137, true, (329943/1000000)⟩⟩, ⟨.polynomial 83, [33, 46, 27, 91, 6, 79, 64], ⟨356, true, (202909/1000000)⟩⟩, ⟨.polynomial 84, [76, 92, 90, 0, 10, 80, 67], ⟨369, true, (29061/250000)⟩⟩, ⟨.polynomial 85, [94, 23, 26, 17, 36, 31, 49], ⟨58, true, (16399/31250)⟩⟩, ⟨.polynomial 86, [34, 11, 36, 87, 97, 44, 43], ⟨25, true, (3799/15625)⟩⟩, ⟨.polynomial 32, [37, 81, 80, 6, 94, 15, 58], ⟨17, true, (131529/500000)⟩⟩, ⟨.polynomial 87, [36, 82, 81, 6, 24, 16, 59], ⟨127, true, (155093/500000)⟩⟩, ⟨.polynomial 33, [82, 26, 23, 17, 33, 83, 60], ⟨178, true, (21001/100000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (21001/100000)⟩, ⟨127, true, (155093/500000)⟩, ⟨17, true, (131529/500000)⟩, ⟨25, true, (3799/15625)⟩, ⟨58, true, (16399/31250)⟩, ⟨369, true, (29061/250000)⟩, ⟨356, true, (202909/1000000)⟩, ⟨137, true, (329943/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [56, 35, 22, 90, 101, 48, 69], ⟨56, true, (6223/25000)⟩⟩, ⟨.polynomial 34, [57, 84, 93, 98, 102, 18, 75], ⟨257, true, (65589/500000)⟩⟩, ⟨.polynomial 89, [44, 85, 90, 99, 57, 19, 45], ⟨14, true, (475933/1000000)⟩⟩, ⟨.polynomial 90, [58, 27, 35, 100, 44, 86, 46], ⟨18, true, (442117/1000000)⟩⟩, ⟨.polynomial 91, [46, 87, 93, 6, 103, 16, 53], ⟨45, true, (438107/1000000)⟩⟩, ⟨.polynomial 92, [0, 85, 45, 89, 2, 86, 67], ⟨79, true, (30977/125000)⟩⟩, ⟨.polynomial 36, [95, 86, 43, 90, 94, 87, 68], ⟨379, true, (247669/1000000)⟩⟩, ⟨.polynomial 37, [107, 22, 98], ⟨24, true, (315527/1000000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (315527/1000000)⟩, ⟨379, true, (247669/1000000)⟩, ⟨79, true, (30977/125000)⟩, ⟨45, true, (438107/1000000)⟩, ⟨18, true, (442117/1000000)⟩, ⟨14, true, (475933/1000000)⟩, ⟨257, true, (65589/500000)⟩, ⟨56, true, (6223/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [108, 103, 18], ⟨28, true, (292861/1000000)⟩⟩, ⟨.polynomial 38, [107, 24, 42], ⟨34, true, (367189/1000000)⟩⟩, ⟨.polynomial 94, [108, 24, 15], ⟨39, true, (397831/1000000)⟩⟩, ⟨.polynomial 95, [57, 108, 68], ⟨45, false, (682027/1000000)⟩⟩, ⟨.polynomial 40, [109, 14, 95], ⟨15, true, (224529/500000)⟩⟩, ⟨.polynomial 96, [110, 7, 94], ⟨59, true, (54227/125000)⟩⟩, ⟨.polynomial 97, [108, 104, 20], ⟨235, true, (388909/1000000)⟩⟩, ⟨.polynomial 98, [109, 26, 101], ⟨123, true, (18007/50000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (18007/50000)⟩, ⟨235, true, (388909/1000000)⟩, ⟨59, true, (54227/125000)⟩, ⟨15, true, (224529/500000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨39, true, (397831/1000000)⟩, ⟨34, true, (367189/1000000)⟩, ⟨28, true, (292861/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨123, true, (18007/50000)⟩, ⟨235, true, (388909/1000000)⟩, ⟨59, true, (54227/125000)⟩, ⟨15, true, (224529/500000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨39, true, (397831/1000000)⟩, ⟨34, true, (367189/1000000)⟩, ⟨28, true, (292861/1000000)⟩, ⟨24, true, (315527/1000000)⟩, ⟨379, true, (247669/1000000)⟩, ⟨45, true, (438107/1000000)⟩, ⟨18, true, (442117/1000000)⟩, ⟨14, true, (475933/1000000)⟩, ⟨257, true, (65589/500000)⟩, ⟨56, true, (6223/25000)⟩, ⟨178, true, (21001/100000)⟩, ⟨127, true, (155093/500000)⟩, ⟨17, true, (131529/500000)⟩, ⟨25, true, (3799/15625)⟩, ⟨58, true, (16399/31250)⟩, ⟨356, true, (202909/1000000)⟩, ⟨137, true, (329943/1000000)⟩, ⟨268, true, (106861/1000000)⟩, ⟨126, true, (8707/50000)⟩, ⟨147, true, (5581/31250)⟩, ⟨46, true, (129527/1000000)⟩, ⟨457, true, (141067/1000000)⟩, ⟨146, true, (20923/62500)⟩, ⟨189, true, (79957/500000)⟩, ⟨139, true, (3681/20000)⟩, ⟨129, true, (51631/500000)⟩, ⟨578, true, (79271/500000)⟩, ⟨357, true, (3117/15625)⟩, ⟨148, true, (48107/250000)⟩, ⟨248, true, (26501/200000)⟩, ⟨48, true, (169131/1000000)⟩, ⟨245, true, (119109/250000)⟩, ⟨38, true, (157861/500000)⟩, ⟨247, false, (77113/125000)⟩, ⟨27, true, (86507/500000)⟩, ⟨279, false, (386379/1000000)⟩, ⟨127, false, (14263/31250)⟩, ⟨79, false, (344117/1000000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨123, false, (21780694507/40000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨13, false, (13652581387/25000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨24, false, (60431548917/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 28, 31, 33, 35, 36, 37, 39, 40, 41, 44, 45, 46, 55, 57, 60, 61, 66, 67, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [76, 23, 27], ⟨124, true, (150477/250000)⟩⟩, ⟨.polynomial 42, [14, 17, 69], ⟨125, true, (133591/250000)⟩⟩, ⟨.polynomial 44, [34, 23, 70], ⟨135, true, (622431/1000000)⟩⟩, ⟨.polynomial 45, [29, 27, 71], ⟨145, true, (412659/1000000)⟩⟩, ⟨.polynomial 46, [72, 35, 19], ⟨158, true, (28847/62500)⟩⟩, ⟨.polynomial 100, [44, 45], ⟨29, true, (107667/1000000)⟩⟩, ⟨.polynomial 47, [9], ⟨13, true, (224529/500000)⟩⟩, ⟨.polynomial 48, [3], ⟨134, false, (587341/1000000)⟩⟩]
def state19 : List Endpoint := [⟨134, false, (587341/1000000)⟩, ⟨13, true, (224529/500000)⟩, ⟨29, true, (107667/1000000)⟩, ⟨158, true, (28847/62500)⟩, ⟨145, true, (412659/1000000)⟩, ⟨135, true, (622431/1000000)⟩, ⟨125, true, (133591/250000)⟩, ⟨124, true, (150477/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [5], ⟨345, false, (377569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 85, 34, 93, 46, 86, 81], ⟨368, true, (33961/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 32, 89, 94, 22, 9, 43], ⟨146, true, (36459/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [73, 31, 25, 93, 4, 14], ⟨16, true, (199899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [73, 83, 0, 94, 18, 85], ⟨346, true, (14697/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 84, 1, 95, 48, 85, 46], ⟨468, true, (122897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [74, 4, 93, 96, 17, 11, 9], ⟨156, true, (245059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [75, 5, 94, 97, 96, 47, 46], ⟨567, true, (32751/250000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (32751/250000)⟩, ⟨156, true, (245059/500000)⟩, ⟨468, true, (122897/1000000)⟩, ⟨346, true, (14697/100000)⟩, ⟨16, true, (199899/1000000)⟩, ⟨146, true, (36459/100000)⟩, ⟨368, true, (33961/250000)⟩, ⟨345, false, (377569/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [76, 6, 95, 98, 96, 45, 44], ⟨169, true, (15987/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 85, 34, 98, 25, 53, 16], ⟨247, true, (220903/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,5, false⟩, [76, 86, 35, 99, 36, 16], ⟨257, true, (66203/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [77, 87, 36, 100, 103, 94, 42], ⟨267, true, (106817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,9, false⟩, [78, 88, 37, 101, 14, 72, 50], ⟨279, false, (384313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [79, 89, 38, 102, 27, 95, 94], ⟨347, true, (299889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [80, 90, 39, 103, 105, 19], ⟨357, true, (3137/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [81, 91, 40, 104, 16, 73], ⟨137, false, (430013/1000000)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (430013/1000000)⟩, ⟨357, true, (3137/15625)⟩, ⟨347, true, (299889/1000000)⟩, ⟨279, false, (384313/1000000)⟩, ⟨267, true, (106817/1000000)⟩, ⟨257, true, (66203/500000)⟩, ⟨247, true, (220903/500000)⟩, ⟨169, true, (15987/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [82, 92, 41, 105, 29, 73, 53], ⟨379, false, (321141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [83, 93, 42, 106, 35, 21], ⟨457, true, (144883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 94, 43, 107, 61, 96, 59], ⟨478, true, (122897/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [85, 95, 44, 108, 38, 73], ⟨178, false, (181683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [83, 99, 51, 106, 64, 102, 24], ⟨456, true, (15227/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [84, 100, 52, 107, 11, 7, 53], ⟨467, true, (131169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [68, 0, 10, 106, 81, 63, 45], ⟨168, false, (475733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, false⟩, [81, 99, 52, 8, 104, 79], ⟨147, false, (251307/1000000)⟩⟩]
def state22 : List Endpoint := [⟨147, false, (251307/1000000)⟩, ⟨168, false, (475733/1000000)⟩, ⟨467, true, (131169/500000)⟩, ⟨456, true, (15227/50000)⟩, ⟨178, false, (181683/500000)⟩, ⟨478, true, (122897/1000000)⟩, ⟨457, true, (144883/1000000)⟩, ⟨379, false, (321141/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨147, false, (251307/1000000)⟩, ⟨168, false, (475733/1000000)⟩, ⟨467, true, (131169/500000)⟩, ⟨456, true, (15227/50000)⟩, ⟨178, false, (181683/500000)⟩, ⟨478, true, (122897/1000000)⟩, ⟨457, true, (144883/1000000)⟩, ⟨379, false, (321141/1000000)⟩, ⟨137, false, (430013/1000000)⟩, ⟨357, true, (3137/15625)⟩, ⟨347, true, (299889/1000000)⟩, ⟨279, false, (384313/1000000)⟩, ⟨267, true, (106817/1000000)⟩, ⟨257, true, (66203/500000)⟩, ⟨169, true, (15987/125000)⟩, ⟨567, true, (32751/250000)⟩, ⟨156, true, (245059/500000)⟩, ⟨468, true, (122897/1000000)⟩, ⟨346, true, (14697/100000)⟩, ⟨146, true, (36459/100000)⟩, ⟨368, true, (33961/250000)⟩, ⟨345, false, (377569/1000000)⟩, ⟨134, false, (587341/1000000)⟩, ⟨13, true, (224529/500000)⟩, ⟨135, true, (622431/1000000)⟩, ⟨125, true, (133591/250000)⟩, ⟨124, true, (150477/250000)⟩, ⟨123, true, (18007/50000)⟩, ⟨235, true, (388909/1000000)⟩, ⟨59, true, (54227/125000)⟩, ⟨15, true, (224529/500000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨34, true, (367189/1000000)⟩, ⟨28, true, (292861/1000000)⟩, ⟨24, true, (315527/1000000)⟩, ⟨379, true, (247669/1000000)⟩, ⟨45, true, (438107/1000000)⟩, ⟨58, true, (16399/31250)⟩, ⟨126, true, (8707/50000)⟩, ⟨147, true, (5581/31250)⟩, ⟨46, true, (129527/1000000)⟩, ⟨139, true, (3681/20000)⟩, ⟨129, true, (51631/500000)⟩, ⟨248, true, (26501/200000)⟩, ⟨127, false, (14263/31250)⟩, ⟨79, false, (344117/1000000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨38, false, (42097555839/100000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (278249/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 51, 55, 56, 57, 61, 62, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 66, 35, 9, 23, 30, 80], ⟨17, true, (283333/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 69, 40, 7, 33, 84, 24], ⟨37, true, (18311/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [52, 68, 71, 8, 28, 27, 44], ⟨127, true, (323967/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [53, 69, 72, 9, 76, 27, 44], ⟨137, true, (2897/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 70, 73, 10, 23, 20, 18], ⟨167, true, (67517/250000)⟩⟩, ⟨.polynomial 50, [87, 45, 23], ⟨34, true, (369497/1000000)⟩⟩, ⟨.polynomial 51, [88, 85, 26], ⟨38, true, (80461/250000)⟩⟩, ⟨.polynomial 0, [88, 6, 75], ⟨15, true, (469333/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (469333/1000000)⟩, ⟨38, true, (80461/250000)⟩, ⟨34, true, (369497/1000000)⟩, ⟨167, true, (67517/250000)⟩, ⟨137, true, (2897/8000)⟩, ⟨127, true, (323967/1000000)⟩, ⟨37, true, (18311/40000)⟩, ⟨17, true, (283333/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 2, [84, 83, 11], ⟨245, true, (24527/50000)⟩⟩, ⟨.polynomial 101, [85, 47, 28], ⟨124, true, (63173/100000)⟩⟩, ⟨.polynomial 54, [86, 22, 12], ⟨247, true, (92431/200000)⟩⟩, ⟨.polynomial 3, [24, 8, 79], ⟨125, true, (549373/1000000)⟩⟩, ⟨.polynomial 55, [21, 8, 80], ⟨135, true, (655893/1000000)⟩⟩, ⟨.polynomial 56, [22, 48, 79], ⟨359, true, (541437/1000000)⟩⟩, ⟨.polynomial 57, [20, 53, 82], ⟨145, true, (16659/40000)⟩⟩, ⟨.polynomial 4, [21, 84, 81], ⟨459, true, (330883/1000000)⟩⟩]
def state24 : List Endpoint := [⟨459, true, (330883/1000000)⟩, ⟨145, true, (16659/40000)⟩, ⟨359, true, (541437/1000000)⟩, ⟨135, true, (655893/1000000)⟩, ⟨125, true, (549373/1000000)⟩, ⟨247, true, (92431/200000)⟩, ⟨124, true, (63173/100000)⟩, ⟨245, true, (24527/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [84, 31, 11], ⟨156, true, (61759/125000)⟩⟩, ⟨.polynomial 102, [51, 9, 102, 53, 78], ⟨25, true, (265591/1000000)⟩⟩, ⟨.polynomial 103, [0, 98, 103, 47, 78], ⟨29, true, (119107/1000000)⟩⟩, ⟨.polynomial 5, [42, 56, 12, 11, 82], ⟨18, true, (503457/1000000)⟩⟩, ⟨.polynomial 7, [43, 99, 102, 0, 82], ⟨16, true, (8417/40000)⟩⟩, ⟨.polynomial 104, [48, 64, 98, 11, 75], ⟨234, true, (13313/100000)⟩⟩, ⟨.polynomial 105, [16, 9, 45, 96, 44], ⟨35, true, (73741/125000)⟩⟩, ⟨.polynomial 105, [86, 45, 46, 97, 10], ⟨34, false, (264521/500000)⟩⟩]
def state25 : List Endpoint := [⟨34, false, (264521/500000)⟩, ⟨35, true, (73741/125000)⟩, ⟨234, true, (13313/100000)⟩, ⟨16, true, (8417/40000)⟩, ⟨18, true, (503457/1000000)⟩, ⟨29, true, (119107/1000000)⟩, ⟨25, true, (265591/1000000)⟩, ⟨156, true, (61759/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨34, false, (264521/500000)⟩, ⟨35, true, (73741/125000)⟩, ⟨234, true, (13313/100000)⟩, ⟨16, true, (8417/40000)⟩, ⟨29, true, (119107/1000000)⟩, ⟨25, true, (265591/1000000)⟩, ⟨156, true, (61759/125000)⟩, ⟨459, true, (330883/1000000)⟩, ⟨145, true, (16659/40000)⟩, ⟨359, true, (541437/1000000)⟩, ⟨135, true, (655893/1000000)⟩, ⟨125, true, (549373/1000000)⟩, ⟨247, true, (92431/200000)⟩, ⟨124, true, (63173/100000)⟩, ⟨245, true, (24527/50000)⟩, ⟨15, true, (469333/1000000)⟩, ⟨38, true, (80461/250000)⟩, ⟨34, true, (369497/1000000)⟩, ⟨137, true, (2897/8000)⟩, ⟨37, true, (18311/40000)⟩, ⟨17, true, (283333/1000000)⟩, ⟨147, false, (251307/1000000)⟩, ⟨168, false, (475733/1000000)⟩, ⟨178, false, (181683/500000)⟩, ⟨478, true, (122897/1000000)⟩, ⟨379, false, (321141/1000000)⟩, ⟨137, false, (430013/1000000)⟩, ⟨347, true, (299889/1000000)⟩, ⟨279, false, (384313/1000000)⟩, ⟨468, true, (122897/1000000)⟩, ⟨368, true, (33961/250000)⟩, ⟨345, false, (377569/1000000)⟩, ⟨134, false, (587341/1000000)⟩, ⟨13, true, (224529/500000)⟩, ⟨235, true, (388909/1000000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨28, true, (292861/1000000)⟩, ⟨379, true, (247669/1000000)⟩, ⟨147, true, (5581/31250)⟩, ⟨139, true, (3681/20000)⟩, ⟨127, false, (14263/31250)⟩, ⟨79, false, (344117/1000000)⟩, ⟨457, false, (102887/500000)⟩, ⟨17, false, (45013/125000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨125, false, (14323618339/20000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨15, false, (13652581387/25000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨35, false, (153619/200000)⟩, ⟨28, false, (198583647261/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24791693153/50000000000)⟩, ⟨345, true, (46381/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 28, 29, 31, 32, 34, 35, 41, 44, 45, 46, 47, 52, 55, 57, 59, 63, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [1, 66, 16, 68, 0], ⟨358, true, (244783/1000000)⟩⟩, ⟨.polynomial 62, [34, 0, 17, 11, 59], ⟨138, true, (417939/1000000)⟩⟩, ⟨.polynomial 106, [3, 41, 35, 11, 51], ⟨39, true, (228951/500000)⟩⟩, ⟨.polynomial 107, [19, 12, 0, 2, 61], ⟨389, true, (186399/500000)⟩⟩, ⟨.polynomial 64, [72, 2, 70, 14, 36], ⟨358, true, (268873/1000000)⟩⟩, ⟨.polynomial 108, [72, 42, 32, 44, 31], ⟨349, true, (206967/500000)⟩⟩, ⟨.polynomial 11, [8, 70, 20, 72, 37], ⟨248, true, (153617/1000000)⟩⟩, ⟨.polynomial 12, [74, 71, 73, 15, 38], ⟨148, true, (224713/1000000)⟩⟩]
def state26 : List Endpoint := [⟨148, true, (224713/1000000)⟩, ⟨248, true, (153617/1000000)⟩, ⟨349, true, (206967/500000)⟩, ⟨358, true, (268873/1000000)⟩, ⟨389, true, (186399/500000)⟩, ⟨39, true, (228951/500000)⟩, ⟨138, true, (417939/1000000)⟩, ⟨358, true, (244783/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [74, 15, 2, 72, 39], ⟨489, true, (183457/1000000)⟩⟩, ⟨.polynomial 109, [14, 17, 24, 23, 62], ⟨45, true, (475911/1000000)⟩⟩, ⟨.polynomial 66, [15, 72, 85, 21, 66], ⟨257, true, (69393/500000)⟩⟩, ⟨.polynomial 14, [12, 73, 86, 21, 67], ⟨357, true, (663/3125)⟩⟩, ⟨.polynomial 110, [7, 19, 21, 76, 56], ⟨345, true, (265163/1000000)⟩⟩, ⟨.polynomial 18, [46, 21, 28, 80, 62], ⟨14, true, (546459/1000000)⟩⟩, ⟨.polynomial 111, [47, 6, 0, 12, 46], ⟨18, true, (112131/200000)⟩⟩, ⟨.polynomial 111, [69, 47, 48, 7, 1], ⟨138, false, (115903/200000)⟩⟩]
def state27 : List Endpoint := [⟨138, false, (115903/200000)⟩, ⟨18, true, (112131/200000)⟩, ⟨14, true, (546459/1000000)⟩, ⟨345, true, (265163/1000000)⟩, ⟨357, true, (663/3125)⟩, ⟨257, true, (69393/500000)⟩, ⟨45, true, (475911/1000000)⟩, ⟨489, true, (183457/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 69, [49, 76, 90, 34, 59], ⟨139, true, (41899/200000)⟩⟩, ⟨.polynomial 112, [27, 9, 15, 25, 49], ⟨158, true, (109459/200000)⟩⟩, ⟨.polynomial 112, [50, 63, 16, 26, 28], ⟨148, false, (330323/1000000)⟩⟩, ⟨.polynomial 72, [86, 79, 2, 57, 45], ⟨149, true, (97121/500000)⟩⟩, ⟨.polynomial 113, [39, 58, 40, 47, 46], ⟨47, true, (387717/1000000)⟩⟩, ⟨.polynomial 114, [40, 81, 41, 58, 47], ⟨79, true, (262191/1000000)⟩⟩, ⟨.polynomial 115, [1, 82, 42, 85, 63], ⟨147, true, (36271/200000)⟩⟩, ⟨.polynomial 116, [35, 85, 12, 0, 65], ⟨127, true, (82797/250000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (82797/250000)⟩, ⟨147, true, (36271/200000)⟩, ⟨79, true, (262191/1000000)⟩, ⟨47, true, (387717/1000000)⟩, ⟨149, true, (97121/500000)⟩, ⟨148, false, (330323/1000000)⟩, ⟨158, true, (109459/200000)⟩, ⟨139, true, (41899/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [36, 84, 0, 87, 45], ⟨279, true, (73397/250000)⟩⟩, ⟨.polynomial 73, [37, 85, 1, 88, 53], ⟨147, true, (191981/1000000)⟩⟩, ⟨.polynomial 74, [53, 88, 14, 0, 52], ⟨457, true, (159577/1000000)⟩⟩, ⟨.polynomial 117, [15, 87, 64, 89, 53], ⟨579, true, (12431/125000)⟩⟩, ⟨.polynomial 118, [44, 20, 13, 94, 12], ⟨48, true, (214771/1000000)⟩⟩, ⟨.polynomial 119, [95, 11, 27, 93, 10], ⟨358, true, (135877/500000)⟩⟩, ⟨.polynomial 120, [34, 90, 104, 5, 71], ⟨129, true, (111533/1000000)⟩⟩, ⟨.polynomial 121, [40, 22, 27, 38, 75], ⟨349, true, (423827/1000000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (423827/1000000)⟩, ⟨129, true, (111533/1000000)⟩, ⟨358, true, (135877/500000)⟩, ⟨48, true, (214771/1000000)⟩, ⟨579, true, (12431/125000)⟩, ⟨457, true, (159577/1000000)⟩, ⟨147, true, (191981/1000000)⟩, ⟨279, true, (73397/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 122, [24, 33, 30, 22, 98, 47, 64], ⟨58, true, (127733/200000)⟩⟩, ⟨.polynomial 123, [6, 107, 5, 19, 96, 48, 79], ⟨17, true, (57601/200000)⟩⟩, ⟨.polynomial 124, [47, 107, 26, 111, 27, 37, 84], ⟨46, true, (14001/100000)⟩⟩, ⟨.polynomial 76, [22, 38, 43, 111, 45, 0, 67], ⟨56, true, (63459/200000)⟩⟩, ⟨.polynomial 125, [23, 14, 43, 55, 4, 111, 84], ⟨47, true, (408619/1000000)⟩⟩, ⟨.polynomial 126, [29, 56, 35, 0, 103, 3, 69], ⟨78, true, (511509/1000000)⟩⟩, ⟨.polynomial 127, [52, 111, 107, 9, 108, 5, 97], ⟨456, true, (314703/1000000)⟩⟩, ⟨.polynomial 128, [99, 75, 14, 24, 8, 1, 79], ⟨89, true, (545309/1000000)⟩⟩]
def state30 : List Endpoint := [⟨89, true, (545309/1000000)⟩, ⟨456, true, (314703/1000000)⟩, ⟨78, true, (511509/1000000)⟩, ⟨47, true, (408619/1000000)⟩, ⟨56, true, (63459/200000)⟩, ⟨46, true, (14001/100000)⟩, ⟨17, true, (57601/200000)⟩, ⟨58, true, (127733/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨89, true, (545309/1000000)⟩, ⟨456, true, (314703/1000000)⟩, ⟨56, true, (63459/200000)⟩, ⟨358, true, (135877/500000)⟩, ⟨48, true, (214771/1000000)⟩, ⟨579, true, (12431/125000)⟩, ⟨457, true, (159577/1000000)⟩, ⟨149, true, (97121/500000)⟩, ⟨158, true, (109459/200000)⟩, ⟨139, true, (41899/200000)⟩, ⟨18, true, (112131/200000)⟩, ⟨14, true, (546459/1000000)⟩, ⟨345, true, (265163/1000000)⟩, ⟨357, true, (663/3125)⟩, ⟨489, true, (183457/1000000)⟩, ⟨148, true, (224713/1000000)⟩, ⟨138, true, (417939/1000000)⟩, ⟨156, true, (61759/125000)⟩, ⟨459, true, (330883/1000000)⟩, ⟨145, true, (16659/40000)⟩, ⟨359, true, (541437/1000000)⟩, ⟨135, true, (655893/1000000)⟩, ⟨125, true, (549373/1000000)⟩, ⟨245, true, (24527/50000)⟩, ⟨15, true, (469333/1000000)⟩, ⟨38, true, (80461/250000)⟩, ⟨34, true, (369497/1000000)⟩, ⟨168, false, (475733/1000000)⟩, ⟨178, false, (181683/500000)⟩, ⟨478, true, (122897/1000000)⟩, ⟨379, false, (321141/1000000)⟩, ⟨137, false, (430013/1000000)⟩, ⟨347, true, (299889/1000000)⟩, ⟨468, true, (122897/1000000)⟩, ⟨368, true, (33961/250000)⟩, ⟨134, false, (587341/1000000)⟩, ⟨13, true, (224529/500000)⟩, ⟨235, true, (388909/1000000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨28, true, (292861/1000000)⟩, ⟨79, false, (344117/1000000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨359, false, (637291/1000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨128, false, (199938311133/250000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨18, false, (88873/125000)⟩, ⟨58, false, (199992736093/250000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨35, false, (153619/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 4, 10, 11, 12, 13, 20, 22, 23, 25, 26, 27, 28, 31, 32, 38, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 115, 116, 117] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 78, [35, 51, 19, 25, 21, 4, 10], ⟨345, false, (347717/1000000)⟩⟩, ⟨.polynomial 78, [13, 11, 20, 26, 22, 5, 52], ⟨134, true, (529483/1000000)⟩⟩, ⟨.polynomial 78, [14, 12, 21, 27, 23, 6, 37], ⟨58, true, (45073/62500)⟩⟩, ⟨.polynomial 129, [15, 3, 21, 28, 23, 7, 54], ⟨349, true, (459233/1000000)⟩⟩, ⟨.polynomial 130, [19, 41, 20, 27, 64, 26, 39], ⟨258, true, (584839/1000000)⟩⟩, ⟨.polynomial 80, [24, 73, 29, 67, 16, 66, 43], ⟨126, true, (195301/1000000)⟩⟩, ⟨.polynomial 81, [21, 70, 22, 68, 66, 0, 41], ⟨268, true, (66341/500000)⟩⟩, ⟨.polynomial 131, [28, 46, 31, 70, 43, 2, 54], ⟨35, true, (311571/500000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (311571/500000)⟩, ⟨268, true, (66341/500000)⟩, ⟨126, true, (195301/1000000)⟩, ⟨258, true, (584839/1000000)⟩, ⟨349, true, (459233/1000000)⟩, ⟨58, true, (45073/62500)⟩, ⟨134, true, (529483/1000000)⟩, ⟨345, false, (347717/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [62, 20, 65, 29, 15, 21, 53], ⟨147, true, (99537/500000)⟩⟩, ⟨.polynomial 31, [15, 18, 14, 7, 66, 30, 40], ⟨459, true, (342047/1000000)⟩⟩, ⟨.polynomial 83, [34, 44, 18, 77, 7, 69, 60], ⟨356, true, (255593/1000000)⟩⟩, ⟨.polynomial 85, [62, 46, 3, 26, 36, 30, 22], ⟨358, false, (71657/200000)⟩⟩, ⟨.polynomial 132, [4, 3, 36, 44, 48, 18, 58], ⟨47, true, (219021/500000)⟩⟩, ⟨.polynomial 133, [5, 42, 16, 0, 38, 19, 64], ⟨347, true, (308737/1000000)⟩⟩, ⟨.polynomial 134, [6, 21, 38, 10, 50, 4, 60], ⟨49, true, (319083/500000)⟩⟩, ⟨.polynomial 135, [7, 29, 18, 0, 40, 5, 66], ⟨349, true, (99461/200000)⟩⟩]
def state32 : List Endpoint := [⟨349, true, (99461/200000)⟩, ⟨49, true, (319083/500000)⟩, ⟨347, true, (308737/1000000)⟩, ⟨47, true, (219021/500000)⟩, ⟨358, false, (71657/200000)⟩, ⟨356, true, (255593/1000000)⟩, ⟨459, true, (342047/1000000)⟩, ⟨147, true, (99537/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨349, true, (99461/200000)⟩, ⟨347, true, (308737/1000000)⟩, ⟨358, false, (71657/200000)⟩, ⟨356, true, (255593/1000000)⟩, ⟨147, true, (99537/500000)⟩, ⟨268, true, (66341/500000)⟩, ⟨58, true, (45073/62500)⟩, ⟨134, true, (529483/1000000)⟩, ⟨345, false, (347717/1000000)⟩, ⟨456, true, (314703/1000000)⟩, ⟨56, true, (63459/200000)⟩, ⟨358, true, (135877/500000)⟩, ⟨48, true, (214771/1000000)⟩, ⟨579, true, (12431/125000)⟩, ⟨457, true, (159577/1000000)⟩, ⟨149, true, (97121/500000)⟩, ⟨18, true, (112131/200000)⟩, ⟨357, true, (663/3125)⟩, ⟨148, true, (224713/1000000)⟩, ⟨138, true, (417939/1000000)⟩, ⟨156, true, (61759/125000)⟩, ⟨135, true, (655893/1000000)⟩, ⟨15, true, (469333/1000000)⟩, ⟨38, true, (80461/250000)⟩, ⟨34, true, (369497/1000000)⟩, ⟨168, false, (475733/1000000)⟩, ⟨178, false, (181683/500000)⟩, ⟨379, false, (321141/1000000)⟩, ⟨468, true, (122897/1000000)⟩, ⟨368, true, (33961/250000)⟩, ⟨134, false, (587341/1000000)⟩, ⟨13, true, (224529/500000)⟩, ⟨45, false, (682027/1000000)⟩, ⟨79, false, (344117/1000000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨158, false, (66523104987/100000000000)⟩, ⟨459, false, (97943259021/250000000000)⟩, ⟨145, false, (25208306847/50000000000)⟩, ⟨135, false, (153619/200000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨14, false, (88873/125000)⟩, ⟨35, false, (153619/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 2, 4, 5, 7, 9, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 29, 31, 32, 33, 37, 40, 41, 42, 43, 44, 46, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 64, 65, 68, 69, 70, 71, 72, 73, 74, 76, 77, 81, 82, 83] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 136, [21, 46, 45, 0, 17, 15, 36], ⟨137, true, (189469/500000)⟩⟩, ⟨.polynomial 137, [2, 45, 47, 22, 1, 46, 38], ⟨379, true, (33709/125000)⟩⟩, ⟨.polynomial 137, [3, 46, 48, 23, 2, 47, 29], ⟨145, true, (84673/200000)⟩⟩, ⟨.polynomial 138, [21, 6, 22, 12, 51, 23, 33], ⟨568, true, (79991/200000)⟩⟩, ⟨.polynomial 89, [28, 49, 11, 55, 35, 18, 45], ⟨357, true, (218379/1000000)⟩⟩, ⟨.polynomial 139, [23, 0, 24, 19, 53, 50, 35], ⟨578, true, (211827/1000000)⟩⟩, ⟨.polynomial 140, [53, 5, 17, 10, 54, 51, 32], ⟨345, true, (269671/1000000)⟩⟩, ⟨.polynomial 141, [28, 57, 29, 36, 38, 3, 32], ⟨35, true, (159941/250000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (159941/250000)⟩, ⟨345, true, (269671/1000000)⟩, ⟨578, true, (211827/1000000)⟩, ⟨357, true, (218379/1000000)⟩, ⟨568, true, (79991/200000)⟩, ⟨145, true, (84673/200000)⟩, ⟨379, true, (33709/125000)⟩, ⟨137, true, (189469/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 141, [29, 58, 30, 37, 39, 4, 50], ⟨168, true, (396249/1000000)⟩⟩, ⟨.polynomial 142, [2, 0, 6, 38, 30, 37, 39], ⟨568, true, (104273/250000)⟩⟩, ⟨.polynomial 143, [2, 53, 32, 8, 41, 23, 43], ⟨135, true, (26819/40000)⟩⟩, ⟨.polynomial 143, [3, 54, 33, 9, 42, 24, 49], ⟨79, true, (150191/500000)⟩⟩, ⟨.polynomial 144, [59, 0, 18, 58, 24, 25, 44], ⟨789, true, (170613/1000000)⟩⟩, ⟨.polynomial 145, [35, 0, 29, 26, 19, 56, 48], ⟨79, true, (61001/200000)⟩⟩, ⟨.polynomial 36, [7, 57, 3, 60, 21, 27, 51], ⟨379, true, (277863/1000000)⟩⟩, ⟨.polynomial 146, [62, 0, 26, 61, 63, 28, 23], ⟨789, true, (86799/500000)⟩⟩]
def state34 : List Endpoint := [⟨789, true, (86799/500000)⟩, ⟨379, true, (277863/1000000)⟩, ⟨79, true, (61001/200000)⟩, ⟨789, true, (170613/1000000)⟩, ⟨79, true, (150191/500000)⟩, ⟨135, true, (26819/40000)⟩, ⟨568, true, (104273/250000)⟩, ⟨168, true, (396249/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨789, true, (86799/500000)⟩, ⟨379, true, (277863/1000000)⟩, ⟨79, true, (61001/200000)⟩, ⟨568, true, (104273/250000)⟩, ⟨578, true, (211827/1000000)⟩, ⟨357, true, (218379/1000000)⟩, ⟨358, false, (71657/200000)⟩, ⟨356, true, (255593/1000000)⟩, ⟨268, true, (66341/500000)⟩, ⟨58, true, (45073/62500)⟩, ⟨56, true, (63459/200000)⟩, ⟨579, true, (12431/125000)⟩, ⟨38, true, (80461/250000)⟩, ⟨589, false, (262704567519/500000000000)⟩, ⟨259, false, (637291/1000000)⟩, ⟨258, false, (382423453431/500000000000)⟩, ⟨35, false, (153619/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 6, 10, 11, 18, 19, 21, 22, 26, 29, 39, 50, 55, 56, 58, 65, 66, 67, 68] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 147, [16, 9, 6], ⟨38, false, (101303/250000)⟩⟩, ⟨.polynomial 147, [17, 13, 10], ⟨358, true, (274917/1000000)⟩⟩, ⟨.polynomial 96, [21, 4, 13], ⟨59, true, (497453/1000000)⟩⟩, ⟨.polynomial 148, [8, 4, 14], ⟨359, true, (59569/100000)⟩⟩, ⟨.polynomial 149, [8, 15, 4], ⟨589, true, (484873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [21, 12, 15, 25, 17, 3], ⟨368, true, (4387/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [5, 0, 24, 26, 3, 2, 1], ⟨569, true, (64333/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 5,9, true⟩, [22, 10, 15, 24, 21, 20], ⟨569, false, (513133/1000000)⟩⟩]
def state35 : List Endpoint := [⟨569, false, (513133/1000000)⟩, ⟨569, true, (64333/125000)⟩, ⟨368, true, (4387/31250)⟩, ⟨589, true, (484873/1000000)⟩, ⟨359, true, (59569/100000)⟩, ⟨59, true, (497453/1000000)⟩, ⟨358, true, (274917/1000000)⟩, ⟨38, false, (101303/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact false_of_endpoints (index := areaIndex (5,6,9))
    (l := 1) (u := 0) (low := (64333/125000)) (high := (513133/1000000))
    hstate35 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmppmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpp
