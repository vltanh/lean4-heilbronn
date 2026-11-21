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

/-! The scalar contradiction of the BC/FS route BoundsRmmppmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmppmpm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21178403979/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (856354709/2500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (551584814151/2200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨34, true, (284379375273/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87580452493/500000000000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (56026910317/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56026910317/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,8,9) true (875879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875879/1000000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,5,9) true (2533742273/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((2533742273/3906250000))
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
    cap_seed hs (0,4,9) true (837457226401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((837457226401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (856354709/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-856354709/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (551584814151/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-551584814151/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (284379375273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-284379375273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (87580452493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-87580452493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1083681/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (433/1000) (38/125) (38/125) (1083681/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (433/1000) (188261683191/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (188261683191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmp.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-188261683191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 43, 31], ⟨245, true, (72973/250000)⟩⟩, ⟨.polynomial 1, [7, 48, 40], ⟨469, false, (689879/1000000)⟩⟩, ⟨.polynomial 2, [66, 43, 64, 47, 9], ⟨29, true, (12949/125000)⟩⟩, ⟨.polynomial 3, [50, 45, 48, 46, 11], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [64, 38, 61, 41, 19], ⟨346, true, (103821/1000000)⟩⟩, ⟨.polynomial 5, [64, 39, 62, 40, 20], ⟨356, true, (76157/500000)⟩⟩, ⟨.polynomial 6, [43, 35, 42, 38, 10], ⟨148, true, (14257/100000)⟩⟩, ⟨.polynomial 7, [66, 30, 61, 42, 19], ⟨357, true, (76157/500000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨346, true, (103821/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (12949/125000)⟩, ⟨469, false, (689879/1000000)⟩, ⟨245, true, (72973/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 37, 61, 44, 10], ⟨48, true, (105077/1000000)⟩⟩, ⟨.polynomial 9, [6, 35, 60, 54, 22], ⟨129, true, (5579/50000)⟩⟩, ⟨.polynomial 10, [55, 30, 6, 34, 8], ⟨279, true, (55617/500000)⟩⟩, ⟨.polynomial 11, [69, 54, 45, 74, 68, 55, 21], ⟨16, true, (19981/200000)⟩⟩, ⟨.polynomial 12, [47, 73, 67, 61, 70, 55, 28], ⟨126, true, (116999/1000000)⟩⟩, ⟨.polynomial 13, [38, 10, 63, 58, 4, 9, 18], ⟨46, true, (5021/50000)⟩⟩, ⟨.polynomial 14, [13, 48, 57, 51, 61, 49, 23], ⟨456, true, (36211/200000)⟩⟩, ⟨.polynomial 15, [41, 64, 5, 10, 60, 49, 22], ⟨369, true, (58427/500000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (58427/500000)⟩, ⟨456, true, (36211/200000)⟩, ⟨46, true, (5021/50000)⟩, ⟨126, true, (116999/1000000)⟩, ⟨16, true, (19981/200000)⟩, ⟨279, true, (55617/500000)⟩, ⟨129, true, (5579/50000)⟩, ⟨48, true, (105077/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 38, 61, 70, 13, 46, 29], ⟨257, true, (29889/250000)⟩⟩, ⟨.polynomial 17, [76, 38, 72, 50, 75, 39, 20], ⟨79, true, (116999/1000000)⟩⟩, ⟨.polynomial 18, [79, 4, 65], ⟨24, true, (14321/50000)⟩⟩, ⟨.polynomial 19, [76, 5, 14], ⟨34, true, (297241/1000000)⟩⟩, ⟨.polynomial 20, [77, 8, 54], ⟨13, true, (57181/200000)⟩⟩, ⟨.polynomial 21, [68, 64, 6], ⟨245, true, (73411/200000)⟩⟩, ⟨.polynomial 22, [5, 11, 44], ⟨259, true, (32379/100000)⟩⟩, ⟨.polynomial 23, [55], ⟨134, false, (721/1000)⟩⟩]
def state2 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨259, true, (32379/100000)⟩, ⟨245, true, (73411/200000)⟩, ⟨13, true, (57181/200000)⟩, ⟨34, true, (297241/1000000)⟩, ⟨24, true, (14321/50000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨257, true, (29889/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [43, 71, 10, 85, 80, 72, 60], ⟨368, true, (23793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [40, 59, 13, 82, 5, 62], ⟨346, true, (21133/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [41, 60, 14, 83, 17, 62, 19], ⟨468, true, (50919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [42, 61, 15, 84, 9, 60, 48], ⟨679, true, (2411/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 51, 80, 82, 8, 66, 65], ⟨347, true, (25177/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [41, 52, 81, 83, 20, 58, 22], ⟨478, true, (50919/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 52, 12, 84, 11, 8, 75], ⟨247, true, (179701/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [42, 53, 13, 85, 92, 74, 27], ⟨267, true, (24617/250000)⟩⟩]
def state3 : List Endpoint := [⟨267, true, (24617/250000)⟩, ⟨247, true, (179701/500000)⟩, ⟨478, true, (50919/500000)⟩, ⟨347, true, (25177/125000)⟩, ⟨679, true, (2411/25000)⟩, ⟨468, true, (50919/500000)⟩, ⟨346, true, (21133/200000)⟩, ⟨368, true, (23793/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 26, 75, 81, 94, 11, 87], ⟨16, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [42, 67, 20, 82, 11, 71, 65], ⟨456, true, (9419/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 68, 21, 83, 3, 5, 61], ⟨467, true, (150751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [43, 1, 78, 82, 80, 12], ⟨269, true, (6859/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [44, 2, 79, 83, 42, 64], ⟨469, false, (313619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 59, 70, 29, 16, 92, 88], ⟨17, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 61, 65, 68, 18, 97, 17], ⟨37, true, (164249/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [2, 11, 63, 4, 84, 3], ⟨279, true, (31761/250000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (31761/250000)⟩, ⟨37, true, (164249/500000)⟩, ⟨17, true, (70257/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨269, true, (6859/50000)⟩, ⟨467, true, (150751/1000000)⟩, ⟨456, true, (9419/50000)⟩, ⟨16, true, (70257/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (31761/250000)⟩, ⟨37, true, (164249/500000)⟩, ⟨17, true, (70257/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨269, true, (6859/50000)⟩, ⟨456, true, (9419/50000)⟩, ⟨16, true, (70257/500000)⟩, ⟨267, true, (24617/250000)⟩, ⟨247, true, (179701/500000)⟩, ⟨478, true, (50919/500000)⟩, ⟨679, true, (2411/25000)⟩, ⟨468, true, (50919/500000)⟩, ⟨346, true, (21133/200000)⟩, ⟨368, true, (23793/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨24, true, (14321/50000)⟩, ⟨257, true, (29889/250000)⟩, ⟨369, true, (58427/500000)⟩, ⟨46, true, (5021/50000)⟩, ⟨129, true, (5579/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 21, 23, 24, 26, 30, 32, 33, 34, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 83, 86, 87, 88, 89, 90, 91, 94, 97, 99, 101, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [68, 36], ⟨58, true, (128213/500000)⟩⟩, ⟨.polynomial 25, [8, 11], ⟨249, true, (350879/500000)⟩⟩, ⟨.polynomial 26, [69, 20, 14], ⟨34, true, (59817/200000)⟩⟩, ⟨.polynomial 27, [70, 9, 56], ⟨13, true, (163257/500000)⟩⟩, ⟨.polynomial 28, [71, 68, 17], ⟨38, true, (60993/200000)⟩⟩, ⟨.polynomial 29, [71, 7, 49], ⟨15, true, (163257/500000)⟩⟩, ⟨.polynomial 30, [69, 10, 23], ⟨239, true, (173517/500000)⟩⟩, ⟨.polynomial 0, [68, 66, 12], ⟨245, true, (18719/50000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (18719/50000)⟩, ⟨239, true, (173517/500000)⟩, ⟨15, true, (163257/500000)⟩, ⟨38, true, (60993/200000)⟩, ⟨13, true, (163257/500000)⟩, ⟨34, true, (59817/200000)⟩, ⟨249, true, (350879/500000)⟩, ⟨58, true, (128213/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [24, 8, 51], ⟨259, true, (849/2500)⟩⟩, ⟨.polynomial 2, [24, 28, 79, 7, 38], ⟨29, true, (1113/10000)⟩⟩, ⟨.polynomial 32, [72, 8, 3, 70, 38], ⟨234, true, (111359/1000000)⟩⟩, ⟨.polynomial 3, [72, 2, 9, 70, 41], ⟨269, true, (35089/250000)⟩⟩, ⟨.polynomial 33, [80, 67, 7, 69, 51], ⟨358, true, (11129/100000)⟩⟩, ⟨.polynomial 4, [10, 66, 80, 69, 50], ⟨346, true, (105929/1000000)⟩⟩, ⟨.polynomial 34, [3, 63, 6, 69, 41], ⟨248, true, (96353/1000000)⟩⟩, ⟨.polynomial 35, [0, 63, 13, 64, 45], ⟨489, true, (107571/1000000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (107571/1000000)⟩, ⟨248, true, (96353/1000000)⟩, ⟨346, true, (105929/1000000)⟩, ⟨358, true, (11129/100000)⟩, ⟨269, true, (35089/250000)⟩, ⟨234, true, (111359/1000000)⟩, ⟨29, true, (1113/10000)⟩, ⟨259, true, (849/2500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [12, 67, 10, 72, 42], ⟨14, true, (54213/200000)⟩⟩, ⟨.polynomial 8, [12, 66, 16, 72, 42], ⟨48, true, (348/3125)⟩⟩, ⟨.polynomial 9, [8, 64, 83, 16, 53], ⟨129, true, (11501/100000)⟩⟩, ⟨.polynomial 10, [17, 29, 7, 64, 22], ⟨279, true, (32177/250000)⟩⟩, ⟨.polynomial 37, [77, 22, 71, 21, 76, 86, 46], ⟨47, true, (174887/1000000)⟩⟩, ⟨.polynomial 12, [75, 90, 15, 84, 17, 80, 59], ⟨126, true, (127207/1000000)⟩⟩, ⟨.polynomial 13, [33, 12, 86, 20, 4, 10, 50], ⟨46, true, (105297/1000000)⟩⟩, ⟨.polynomial 14, [15, 76, 82, 79, 84, 77, 54], ⟨456, true, (96441/500000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (96441/500000)⟩, ⟨46, true, (105297/1000000)⟩, ⟨126, true, (127207/1000000)⟩, ⟨47, true, (174887/1000000)⟩, ⟨279, true, (32177/250000)⟩, ⟨129, true, (11501/100000)⟩, ⟨48, true, (348/3125)⟩, ⟨14, true, (54213/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [70, 87, 5, 10, 22, 77, 53], ⟨369, true, (23673/200000)⟩⟩, ⟨.polynomial 38, [10, 0, 9, 88, 23, 38, 53], ⟨346, true, (59879/500000)⟩⟩, ⟨.polynomial 39, [94, 47, 13, 9, 21, 77, 40], ⟨58, true, (132441/500000)⟩⟩, ⟨.polynomial 16, [42, 70, 25, 93, 17, 77, 62], ⟨257, true, (122097/1000000)⟩⟩, ⟨.polynomial 17, [96, 70, 22, 80, 24, 71, 54], ⟨79, true, (127207/1000000)⟩⟩, ⟨.polynomial 18, [98, 6, 90], ⟨24, true, (291297/1000000)⟩⟩, ⟨.polynomial 19, [97, 7, 4], ⟨34, true, (63611/200000)⟩⟩, ⟨.polynomial 21, [92, 90, 7], ⟨245, true, (189441/500000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (189441/500000)⟩, ⟨34, true, (63611/200000)⟩, ⟨24, true, (291297/1000000)⟩, ⟨79, true, (127207/1000000)⟩, ⟨257, true, (122097/1000000)⟩, ⟨58, true, (132441/500000)⟩, ⟨346, true, (59879/500000)⟩, ⟨369, true, (23673/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [4, 12, 75], ⟨259, true, (68761/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 94, 10, 102, 28, 95, 88], ⟨368, true, (12259/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 92, 98, 103, 13, 42, 43], ⟨467, true, (160973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 88, 41, 102, 17, 90, 56], ⟨468, true, (102739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 80, 38, 102, 18, 85, 57], ⟨478, true, (102739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 8, 103, 7, 5, 35], ⟨247, true, (91831/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 81, 9, 104, 107, 97, 26], ⟨267, true, (99789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 61, 98, 102, 109, 35, 33], ⟨16, true, (37891/250000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (37891/250000)⟩, ⟨267, true, (99789/1000000)⟩, ⟨247, true, (91831/250000)⟩, ⟨478, true, (102739/1000000)⟩, ⟨468, true, (102739/1000000)⟩, ⟨467, true, (160973/1000000)⟩, ⟨368, true, (12259/100000)⟩, ⟨259, true, (68761/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (37891/250000)⟩, ⟨267, true, (99789/1000000)⟩, ⟨247, true, (91831/250000)⟩, ⟨478, true, (102739/1000000)⟩, ⟨468, true, (102739/1000000)⟩, ⟨467, true, (160973/1000000)⟩, ⟨368, true, (12259/100000)⟩, ⟨259, true, (68761/200000)⟩, ⟨245, true, (189441/500000)⟩, ⟨34, true, (63611/200000)⟩, ⟨24, true, (291297/1000000)⟩, ⟨257, true, (122097/1000000)⟩, ⟨58, true, (132441/500000)⟩, ⟨346, true, (59879/500000)⟩, ⟨369, true, (23673/200000)⟩, ⟨456, true, (96441/500000)⟩, ⟨126, true, (127207/1000000)⟩, ⟨279, true, (32177/250000)⟩, ⟨129, true, (11501/100000)⟩, ⟨248, true, (96353/1000000)⟩, ⟨15, true, (163257/500000)⟩, ⟨13, true, (163257/500000)⟩, ⟨249, true, (350879/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 25, 34, 36, 38, 43, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [36, 57, 16, 66, 17, 56, 46], ⟨679, true, (98119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [36, 16, 64, 65, 23, 8], ⟨269, true, (140923/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 49, 58, 27, 23, 22, 70], ⟨17, true, (37891/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 51, 54, 57, 12, 74, 24], ⟨37, true, (354833/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [27, 3, 53, 9, 26, 2], ⟨279, true, (13067/100000)⟩⟩, ⟨.polynomial 25, [6, 4], ⟨249, true, (352379/500000)⟩⟩, ⟨.polynomial 27, [76, 6, 63], ⟨13, true, (84391/250000)⟩⟩, ⟨.polynomial 28, [77, 74, 13], ⟨38, true, (30859/100000)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (30859/100000)⟩, ⟨13, true, (84391/250000)⟩, ⟨249, true, (352379/500000)⟩, ⟨279, true, (13067/100000)⟩, ⟨37, true, (354833/1000000)⟩, ⟨17, true, (37891/250000)⟩, ⟨269, true, (140923/1000000)⟩, ⟨679, true, (98119/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [77, 5, 56], ⟨15, true, (84391/250000)⟩⟩, ⟨.polynomial 30, [75, 7, 23], ⟨239, true, (11009/31250)⟩⟩, ⟨.polynomial 31, [21, 5, 57], ⟨259, true, (345767/1000000)⟩⟩, ⟨.polynomial 2, [21, 29, 84, 5, 45], ⟨29, true, (56693/500000)⟩⟩, ⟨.polynomial 32, [77, 6, 2, 31, 45], ⟨234, true, (7099/62500)⟩⟩, ⟨.polynomial 3, [77, 2, 7, 76, 48], ⟨269, true, (17699/125000)⟩⟩, ⟨.polynomial 33, [85, 73, 6, 75, 57], ⟨358, true, (11189/100000)⟩⟩, ⟨.polynomial 34, [2, 68, 23, 74, 47], ⟨248, true, (97687/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (97687/1000000)⟩, ⟨358, true, (11189/100000)⟩, ⟨269, true, (17699/125000)⟩, ⟨234, true, (7099/62500)⟩, ⟨29, true, (56693/500000)⟩, ⟨259, true, (345767/1000000)⟩, ⟨239, true, (11009/31250)⟩, ⟨15, true, (84391/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [0, 68, 10, 69, 51], ⟨489, true, (21631/200000)⟩⟩, ⟨.polynomial 36, [10, 72, 8, 77, 48], ⟨14, true, (140119/500000)⟩⟩, ⟨.polynomial 8, [10, 71, 30, 77, 48], ⟨48, true, (28439/250000)⟩⟩, ⟨.polynomial 9, [7, 69, 87, 13, 59], ⟨129, true, (58019/500000)⟩⟩, ⟨.polynomial 10, [14, 19, 6, 69, 43], ⟨279, true, (131239/1000000)⟩⟩, ⟨.polynomial 37, [82, 18, 76, 17, 81, 90, 52], ⟨47, true, (185087/1000000)⟩⟩, ⟨.polynomial 12, [80, 94, 13, 88, 15, 85, 64], ⟨126, true, (129581/1000000)⟩⟩, ⟨.polynomial 13, [27, 11, 90, 17, 4, 9, 56], ⟨46, true, (106519/1000000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (106519/1000000)⟩, ⟨126, true, (129581/1000000)⟩, ⟨47, true, (185087/1000000)⟩, ⟨279, true, (131239/1000000)⟩, ⟨129, true, (58019/500000)⟩, ⟨48, true, (28439/250000)⟩, ⟨14, true, (140119/500000)⟩, ⟨489, true, (21631/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [32, 81, 87, 84, 88, 82, 60], ⟨456, true, (193527/1000000)⟩⟩, ⟨.polynomial 15, [75, 91, 5, 38, 19, 82, 59], ⟨369, true, (60323/500000)⟩⟩, ⟨.polynomial 38, [10, 0, 9, 92, 20, 32, 59], ⟨346, true, (61789/500000)⟩⟩, ⟨.polynomial 39, [98, 53, 12, 9, 19, 82, 51], ⟨58, true, (133967/500000)⟩⟩, ⟨.polynomial 16, [38, 75, 22, 97, 16, 82, 68], ⟨257, true, (123203/1000000)⟩⟩, ⟨.polynomial 17, [100, 75, 20, 85, 22, 76, 60], ⟨79, true, (129581/1000000)⟩⟩, ⟨.polynomial 18, [102, 6, 94], ⟨24, true, (292519/1000000)⟩⟩, ⟨.polynomial 19, [101, 7, 4], ⟨34, true, (323097/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (323097/1000000)⟩, ⟨24, true, (292519/1000000)⟩, ⟨79, true, (129581/1000000)⟩, ⟨257, true, (123203/1000000)⟩, ⟨58, true, (133967/500000)⟩, ⟨346, true, (61789/500000)⟩, ⟨369, true, (60323/500000)⟩, ⟨456, true, (193527/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [96, 95, 7], ⟨245, true, (379527/1000000)⟩⟩, ⟨.polynomial 22, [4, 12, 80], ⟨259, true, (173721/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 98, 10, 106, 26, 99, 93], ⟨368, true, (15387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 97, 102, 107, 13, 37, 38], ⟨467, true, (164793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 93, 36, 106, 17, 95, 62], ⟨468, true, (103083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 85, 34, 106, 18, 90, 63], ⟨478, true, (103083/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 85, 8, 107, 7, 5, 32], ⟨247, true, (184503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 86, 9, 108, 111, 102, 25], ⟨267, true, (49983/500000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (49983/500000)⟩, ⟨247, true, (184503/500000)⟩, ⟨478, true, (103083/1000000)⟩, ⟨468, true, (103083/1000000)⟩, ⟨467, true, (164793/1000000)⟩, ⟨368, true, (15387/125000)⟩, ⟨259, true, (173721/500000)⟩, ⟨245, true, (379527/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨267, true, (49983/500000)⟩, ⟨247, true, (184503/500000)⟩, ⟨478, true, (103083/1000000)⟩, ⟨468, true, (103083/1000000)⟩, ⟨467, true, (164793/1000000)⟩, ⟨368, true, (15387/125000)⟩, ⟨259, true, (173721/500000)⟩, ⟨245, true, (379527/1000000)⟩, ⟨34, true, (323097/1000000)⟩, ⟨24, true, (292519/1000000)⟩, ⟨257, true, (123203/1000000)⟩, ⟨58, true, (133967/500000)⟩, ⟨346, true, (61789/500000)⟩, ⟨369, true, (60323/500000)⟩, ⟨456, true, (193527/1000000)⟩, ⟨126, true, (129581/1000000)⟩, ⟨279, true, (131239/1000000)⟩, ⟨129, true, (58019/500000)⟩, ⟨248, true, (97687/1000000)⟩, ⟨15, true, (84391/250000)⟩, ⟨13, true, (84391/250000)⟩, ⟨249, true, (352379/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 24, 31, 33, 34, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 26, 62, 65, 72, 20, 19], ⟨16, true, (4823/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [36, 57, 16, 66, 17, 56, 46], ⟨679, true, (49241/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [36, 16, 64, 65, 23, 8], ⟨269, true, (70909/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 49, 58, 27, 23, 22, 70], ⟨17, true, (4823/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 51, 54, 57, 12, 74, 24], ⟨37, true, (90009/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [27, 3, 53, 9, 26, 2], ⟨279, true, (823/6250)⟩⟩, ⟨.polynomial 25, [6, 4], ⟨249, true, (352649/500000)⟩⟩, ⟨.polynomial 27, [76, 6, 63], ⟨13, true, (21271/62500)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (21271/62500)⟩, ⟨249, true, (352649/500000)⟩, ⟨279, true, (823/6250)⟩, ⟨37, true, (90009/250000)⟩, ⟨17, true, (4823/31250)⟩, ⟨269, true, (70909/500000)⟩, ⟨679, true, (49241/500000)⟩, ⟨16, true, (4823/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [77, 74, 13], ⟨38, true, (38637/125000)⟩⟩, ⟨.polynomial 29, [77, 5, 56], ⟨15, true, (21271/62500)⟩⟩, ⟨.polynomial 30, [75, 7, 23], ⟨239, true, (44433/125000)⟩⟩, ⟨.polynomial 31, [21, 5, 57], ⟨259, true, (347883/1000000)⟩⟩, ⟨.polynomial 2, [21, 29, 84, 5, 45], ⟨29, true, (113949/1000000)⟩⟩, ⟨.polynomial 32, [77, 6, 2, 31, 45], ⟨234, true, (28633/250000)⟩⟩, ⟨.polynomial 3, [77, 2, 7, 76, 48], ⟨269, true, (2839/20000)⟩⟩, ⟨.polynomial 33, [85, 73, 6, 75, 57], ⟨358, true, (55987/500000)⟩⟩]
def state16 : List Endpoint := [⟨358, true, (55987/500000)⟩, ⟨269, true, (2839/20000)⟩, ⟨234, true, (28633/250000)⟩, ⟨29, true, (113949/1000000)⟩, ⟨259, true, (347883/1000000)⟩, ⟨239, true, (44433/125000)⟩, ⟨15, true, (21271/62500)⟩, ⟨38, true, (38637/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [8, 0, 7, 73, 57], ⟨138, true, (116829/500000)⟩⟩, ⟨.polynomial 41, [77, 0, 75, 74, 40], ⟨358, true, (112019/1000000)⟩⟩, ⟨.polynomial 34, [4, 70, 25, 76, 49], ⟨248, true, (98003/1000000)⟩⟩, ⟨.polynomial 35, [0, 70, 12, 71, 53], ⟨489, true, (108271/1000000)⟩⟩, ⟨.polynomial 36, [12, 74, 10, 79, 50], ⟨14, true, (14127/50000)⟩⟩, ⟨.polynomial 8, [12, 73, 32, 79, 50], ⟨48, true, (57231/500000)⟩⟩, ⟨.polynomial 9, [9, 71, 89, 15, 61], ⟨129, true, (23257/200000)⟩⟩, ⟨.polynomial 10, [16, 21, 8, 71, 45], ⟨279, true, (16473/125000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (16473/125000)⟩, ⟨129, true, (23257/200000)⟩, ⟨48, true, (57231/500000)⟩, ⟨14, true, (14127/50000)⟩, ⟨489, true, (108271/1000000)⟩, ⟨248, true, (98003/1000000)⟩, ⟨358, true, (112019/1000000)⟩, ⟨138, true, (116829/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [84, 20, 78, 19, 83, 92, 54], ⟨47, true, (93597/500000)⟩⟩, ⟨.polynomial 12, [82, 96, 15, 90, 17, 87, 66], ⟨126, true, (2034/15625)⟩⟩, ⟨.polynomial 13, [29, 13, 92, 19, 4, 11, 58], ⟨46, true, (106849/1000000)⟩⟩, ⟨.polynomial 14, [34, 83, 89, 86, 90, 84, 62], ⟨456, true, (9681/50000)⟩⟩, ⟨.polynomial 15, [77, 93, 5, 40, 21, 84, 61], ⟨369, true, (60623/500000)⟩⟩, ⟨.polynomial 38, [10, 0, 9, 94, 22, 34, 61], ⟨346, true, (24837/200000)⟩⟩, ⟨.polynomial 39, [100, 55, 12, 9, 21, 84, 53], ⟨58, true, (134269/500000)⟩⟩, ⟨.polynomial 16, [40, 77, 24, 99, 18, 84, 70], ⟨257, true, (61731/500000)⟩⟩]
def state18 : List Endpoint := [⟨257, true, (61731/500000)⟩, ⟨58, true, (134269/500000)⟩, ⟨346, true, (24837/200000)⟩, ⟨369, true, (60623/500000)⟩, ⟨456, true, (9681/50000)⟩, ⟨46, true, (106849/1000000)⟩, ⟨126, true, (2034/15625)⟩, ⟨47, true, (93597/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨257, true, (61731/500000)⟩, ⟨58, true, (134269/500000)⟩, ⟨346, true, (24837/200000)⟩, ⟨369, true, (60623/500000)⟩, ⟨456, true, (9681/50000)⟩, ⟨46, true, (106849/1000000)⟩, ⟨126, true, (2034/15625)⟩, ⟨47, true, (93597/500000)⟩, ⟨279, true, (16473/125000)⟩, ⟨129, true, (23257/200000)⟩, ⟨48, true, (57231/500000)⟩, ⟨248, true, (98003/1000000)⟩, ⟨358, true, (112019/1000000)⟩, ⟨269, true, (2839/20000)⟩, ⟨15, true, (21271/62500)⟩, ⟨38, true, (38637/125000)⟩, ⟨13, true, (21271/62500)⟩, ⟨249, true, (352649/500000)⟩, ⟨17, true, (4823/31250)⟩, ⟨16, true, (4823/31250)⟩, ⟨247, true, (184503/500000)⟩, ⟨478, true, (103083/1000000)⟩, ⟨469, false, (313619/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 22, 23, 24, 25, 28, 31, 33, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 17, [69, 44, 14, 54, 16, 45, 30], ⟨79, true, (2034/15625)⟩⟩, ⟨.polynomial 18, [71, 6, 63], ⟨24, true, (292849/1000000)⟩⟩, ⟨.polynomial 19, [70, 7, 4], ⟨34, true, (162017/500000)⟩⟩, ⟨.polynomial 21, [65, 64, 7], ⟨245, true, (18981/50000)⟩⟩, ⟨.polynomial 22, [4, 12, 49], ⟨259, true, (174123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 67, 10, 75, 20, 68, 62], ⟨368, true, (61583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 66, 71, 76, 13, 26, 27], ⟨467, true, (41423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 62, 26, 75, 17, 64, 32], ⟨468, true, (6449/62500)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (6449/62500)⟩, ⟨467, true, (41423/250000)⟩, ⟨368, true, (61583/500000)⟩, ⟨259, true, (174123/500000)⟩, ⟨245, true, (18981/50000)⟩, ⟨34, true, (162017/500000)⟩, ⟨24, true, (292849/1000000)⟩, ⟨79, true, (2034/15625)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 54, 26, 75, 18, 59, 33], ⟨478, true, (6449/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [46, 54, 8, 76, 7, 5, 26], ⟨247, true, (369399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [47, 55, 9, 77, 80, 71, 23], ⟨267, true, (50009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 37, 72, 75, 82, 27, 25], ⟨16, true, (155031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 67, 18, 76, 20, 66, 56], ⟨679, true, (308/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 17, 74, 75, 30, 8], ⟨269, true, (141999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 59, 68, 38, 30, 28, 80], ⟨17, true, (155031/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 61, 64, 67, 12, 84, 31], ⟨37, true, (180561/500000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (180561/500000)⟩, ⟨17, true, (155031/1000000)⟩, ⟨269, true, (141999/1000000)⟩, ⟨679, true, (308/3125)⟩, ⟨16, true, (155031/1000000)⟩, ⟨267, true, (50009/500000)⟩, ⟨247, true, (369399/1000000)⟩, ⟨478, true, (6449/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [38, 3, 63, 9, 33, 2], ⟨279, true, (131879/1000000)⟩⟩, ⟨.polynomial 25, [6, 4], ⟨249, true, (176357/250000)⟩⟩, ⟨.polynomial 27, [86, 6, 73], ⟨13, true, (341031/1000000)⟩⟩, ⟨.polynomial 28, [87, 84, 13], ⟨38, true, (154583/500000)⟩⟩, ⟨.polynomial 29, [87, 5, 66], ⟨15, true, (341031/1000000)⟩⟩, ⟨.polynomial 30, [85, 7, 24], ⟨239, true, (71249/200000)⟩⟩, ⟨.polynomial 31, [22, 5, 67], ⟨259, true, (348341/1000000)⟩⟩, ⟨.polynomial 2, [21, 32, 94, 5, 56], ⟨29, true, (11409/100000)⟩⟩]
def state21 : List Endpoint := [⟨29, true, (11409/100000)⟩, ⟨259, true, (348341/1000000)⟩, ⟨239, true, (71249/200000)⟩, ⟨15, true, (341031/1000000)⟩, ⟨38, true, (154583/500000)⟩, ⟨13, true, (341031/1000000)⟩, ⟨249, true, (176357/250000)⟩, ⟨279, true, (131879/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [87, 6, 2, 35, 56], ⟨234, true, (57381/500000)⟩⟩, ⟨.polynomial 3, [87, 2, 7, 86, 59], ⟨269, true, (142029/1000000)⟩⟩, ⟨.polynomial 40, [7, 38, 6, 82, 67], ⟨138, true, (14613/62500)⟩⟩, ⟨.polynomial 41, [86, 0, 84, 83, 50], ⟨358, true, (112047/1000000)⟩⟩, ⟨.polynomial 34, [3, 79, 24, 85, 59], ⟨248, true, (24517/250000)⟩⟩, ⟨.polynomial 35, [0, 79, 11, 80, 63], ⟨489, true, (108297/1000000)⟩⟩, ⟨.polynomial 36, [11, 83, 9, 88, 60], ⟨14, true, (283117/1000000)⟩⟩, ⟨.polynomial 8, [11, 82, 32, 88, 60], ⟨48, true, (28649/250000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (28649/250000)⟩, ⟨14, true, (283117/1000000)⟩, ⟨489, true, (108297/1000000)⟩, ⟨248, true, (24517/250000)⟩, ⟨358, true, (112047/1000000)⟩, ⟨138, true, (14613/62500)⟩, ⟨269, true, (142029/1000000)⟩, ⟨234, true, (57381/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨48, true, (28649/250000)⟩, ⟨14, true, (283117/1000000)⟩, ⟨489, true, (108297/1000000)⟩, ⟨248, true, (24517/250000)⟩, ⟨358, true, (112047/1000000)⟩, ⟨269, true, (142029/1000000)⟩, ⟨29, true, (11409/100000)⟩, ⟨15, true, (341031/1000000)⟩, ⟨38, true, (154583/500000)⟩, ⟨13, true, (341031/1000000)⟩, ⟨249, true, (176357/250000)⟩, ⟨37, true, (180561/500000)⟩, ⟨17, true, (155031/1000000)⟩, ⟨679, true, (308/3125)⟩, ⟨16, true, (155031/1000000)⟩, ⟨247, true, (369399/1000000)⟩, ⟨478, true, (6449/62500)⟩, ⟨468, true, (6449/62500)⟩, ⟨368, true, (61583/500000)⟩, ⟨245, true, (18981/50000)⟩, ⟨24, true, (292849/1000000)⟩, ⟨346, true, (24837/200000)⟩, ⟨469, false, (313619/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 8, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 26, 28, 30, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 9, [6, 48, 66, 10, 39], ⟨129, true, (116347/1000000)⟩⟩, ⟨.polynomial 10, [11, 14, 6, 48, 23], ⟨279, true, (2061/15625)⟩⟩, ⟨.polynomial 37, [61, 14, 55, 13, 60, 69, 32], ⟨47, true, (46913/250000)⟩⟩, ⟨.polynomial 12, [59, 73, 10, 67, 12, 64, 44], ⟨126, true, (65163/500000)⟩⟩, ⟨.polynomial 13, [21, 10, 69, 14, 4, 9, 36], ⟨46, true, (26731/250000)⟩⟩, ⟨.polynomial 14, [24, 60, 66, 63, 67, 61, 40], ⟨456, true, (193633/1000000)⟩⟩, ⟨.polynomial 15, [54, 70, 5, 27, 16, 61, 39], ⟨369, true, (121349/1000000)⟩⟩, ⟨.polynomial 38, [10, 0, 9, 71, 17, 25, 39], ⟨346, true, (62141/500000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (62141/500000)⟩, ⟨369, true, (121349/1000000)⟩, ⟨456, true, (193633/1000000)⟩, ⟨46, true, (26731/250000)⟩, ⟨126, true, (65163/500000)⟩, ⟨47, true, (46913/250000)⟩, ⟨279, true, (2061/15625)⟩, ⟨129, true, (116347/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [77, 33, 12, 9, 16, 61, 31], ⟨58, true, (134333/500000)⟩⟩, ⟨.polynomial 16, [29, 54, 19, 76, 15, 61, 48], ⟨257, true, (15441/125000)⟩⟩, ⟨.polynomial 17, [79, 54, 17, 64, 19, 55, 40], ⟨79, true, (65163/500000)⟩⟩, ⟨.polynomial 18, [81, 6, 73], ⟨24, true, (73231/250000)⟩⟩, ⟨.polynomial 19, [80, 7, 4], ⟨34, true, (162103/500000)⟩⟩, ⟨.polynomial 21, [75, 74, 7], ⟨245, true, (379633/1000000)⟩⟩, ⟨.polynomial 22, [4, 12, 59], ⟨259, true, (21777/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 77, 10, 85, 23, 78, 72], ⟨368, true, (15397/125000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (15397/125000)⟩, ⟨259, true, (21777/62500)⟩, ⟨245, true, (379633/1000000)⟩, ⟨34, true, (162103/500000)⟩, ⟨24, true, (73231/250000)⟩, ⟨79, true, (65163/500000)⟩, ⟨257, true, (15441/125000)⟩, ⟨58, true, (134333/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 76, 81, 86, 13, 31, 32], ⟨467, true, (165909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 72, 31, 85, 17, 74, 42], ⟨468, true, (103203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 64, 30, 85, 18, 69, 43], ⟨478, true, (103203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 64, 8, 86, 7, 5, 29], ⟨247, true, (369489/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 65, 9, 87, 90, 81, 25], ⟨267, true, (100029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [57, 47, 82, 85, 92, 30, 28], ⟨16, true, (31041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 77, 18, 86, 20, 76, 66], ⟨679, true, (98577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [57, 17, 84, 85, 33, 8], ⟨269, true, (71021/500000)⟩⟩]
def state25 : List Endpoint := [⟨269, true, (71021/500000)⟩, ⟨679, true, (98577/1000000)⟩, ⟨16, true, (31041/200000)⟩, ⟨267, true, (100029/1000000)⟩, ⟨247, true, (369489/1000000)⟩, ⟨478, true, (103203/1000000)⟩, ⟨468, true, (103203/1000000)⟩, ⟨467, true, (165909/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 69, 78, 48, 33, 31, 90], ⟨17, true, (31041/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 71, 74, 77, 12, 94, 34], ⟨37, true, (45169/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [48, 3, 73, 9, 36, 2], ⟨279, true, (5277/40000)⟩⟩, ⟨.polynomial 25, [6, 4], ⟨249, true, (44091/62500)⟩⟩, ⟨.polynomial 27, [96, 6, 83], ⟨13, true, (68241/200000)⟩⟩, ⟨.polynomial 28, [97, 94, 13], ⟨38, true, (38647/125000)⟩⟩, ⟨.polynomial 29, [97, 5, 76], ⟨15, true, (68241/200000)⟩⟩, ⟨.polynomial 30, [95, 7, 24], ⟨239, true, (356391/1000000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (356391/1000000)⟩, ⟨15, true, (68241/200000)⟩, ⟨38, true, (38647/125000)⟩, ⟨13, true, (68241/200000)⟩, ⟨249, true, (44091/62500)⟩, ⟨279, true, (5277/40000)⟩, ⟨37, true, (45169/125000)⟩, ⟨17, true, (31041/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨239, true, (356391/1000000)⟩, ⟨15, true, (68241/200000)⟩, ⟨38, true, (38647/125000)⟩, ⟨13, true, (68241/200000)⟩, ⟨249, true, (44091/62500)⟩, ⟨279, true, (5277/40000)⟩, ⟨37, true, (45169/125000)⟩, ⟨17, true, (31041/200000)⟩, ⟨679, true, (98577/1000000)⟩, ⟨247, true, (369489/1000000)⟩, ⟨478, true, (103203/1000000)⟩, ⟨468, true, (103203/1000000)⟩, ⟨368, true, (15397/125000)⟩, ⟨245, true, (379633/1000000)⟩, ⟨24, true, (73231/250000)⟩, ⟨257, true, (15441/125000)⟩, ⟨58, true, (134333/500000)⟩, ⟨346, true, (62141/500000)⟩, ⟨129, true, (116347/1000000)⟩, ⟨248, true, (24517/250000)⟩, ⟨469, false, (313619/500000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 16, 18, 20, 22, 23, 24, 31, 35, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [15, 5, 40], ⟨259, true, (348453/1000000)⟩⟩, ⟨.polynomial 2, [15, 19, 67, 5, 31], ⟨29, true, (114123/1000000)⟩⟩, ⟨.polynomial 32, [60, 6, 2, 21, 31], ⟨234, true, (14351/125000)⟩⟩, ⟨.polynomial 3, [60, 2, 7, 59, 34], ⟨269, true, (4439/31250)⟩⟩, ⟨.polynomial 34, [1, 50, 17, 56, 32], ⟨248, true, (98079/1000000)⟩⟩, ⟨.polynomial 35, [0, 50, 9, 51, 36], ⟨489, true, (54151/500000)⟩⟩, ⟨.polynomial 8, [8, 52, 22, 58, 32], ⟨48, true, (114623/1000000)⟩⟩, ⟨.polynomial 9, [5, 50, 68, 11, 43], ⟨129, true, (116361/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (116361/1000000)⟩, ⟨48, true, (114623/1000000)⟩, ⟨489, true, (54151/500000)⟩, ⟨248, true, (98079/1000000)⟩, ⟨269, true, (4439/31250)⟩, ⟨234, true, (14351/125000)⟩, ⟨29, true, (114123/1000000)⟩, ⟨259, true, (348453/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 10, [12, 16, 4, 50, 28], ⟨279, true, (131931/1000000)⟩⟩, ⟨.polynomial 37, [63, 16, 57, 15, 62, 71, 36], ⟨47, true, (187753/1000000)⟩⟩, ⟨.polynomial 12, [61, 75, 11, 69, 13, 66, 47], ⟨126, true, (130363/1000000)⟩⟩, ⟨.polynomial 13, [22, 9, 71, 15, 4, 7, 40], ⟨46, true, (5347/50000)⟩⟩, ⟨.polynomial 14, [25, 62, 68, 65, 69, 63, 44], ⟨456, true, (38727/200000)⟩⟩, ⟨.polynomial 15, [56, 72, 5, 30, 17, 63, 43], ⟨369, true, (121367/1000000)⟩⟩, ⟨.polynomial 38, [9, 0, 8, 73, 18, 26, 43], ⟨346, true, (124299/1000000)⟩⟩, ⟨.polynomial 16, [29, 55, 19, 77, 13, 62, 51], ⟨257, true, (123543/1000000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (123543/1000000)⟩, ⟨346, true, (124299/1000000)⟩, ⟨369, true, (121367/1000000)⟩, ⟨456, true, (38727/200000)⟩, ⟨46, true, (5347/50000)⟩, ⟨126, true, (130363/1000000)⟩, ⟨47, true, (187753/1000000)⟩, ⟨279, true, (131931/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [80, 55, 17, 65, 19, 56, 43], ⟨79, true, (130363/1000000)⟩⟩, ⟨.polynomial 18, [82, 5, 74], ⟨24, true, (14647/50000)⟩⟩, ⟨.polynomial 19, [81, 6, 3], ⟨34, true, (324239/1000000)⟩⟩, ⟨.polynomial 21, [76, 75, 6], ⟨245, true, (75927/200000)⟩⟩, ⟨.polynomial 22, [4, 11, 60], ⟨259, true, (174237/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 76, 81, 86, 11, 30, 31], ⟨467, true, (33191/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 63, 29, 84, 15, 68, 44], ⟨478, true, (103207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 63, 6, 85, 5, 3, 27], ⟨247, true, (369509/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (369509/1000000)⟩, ⟨478, true, (103207/1000000)⟩, ⟨467, true, (33191/200000)⟩, ⟨259, true, (174237/500000)⟩, ⟨245, true, (75927/200000)⟩, ⟨34, true, (324239/1000000)⟩, ⟨24, true, (14647/50000)⟩, ⟨79, true, (130363/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨247, true, (369509/1000000)⟩, ⟨478, true, (103207/1000000)⟩, ⟨467, true, (33191/200000)⟩, ⟨259, true, (174237/500000)⟩, ⟨34, true, (324239/1000000)⟩, ⟨24, true, (14647/50000)⟩, ⟨79, true, (130363/1000000)⟩, ⟨257, true, (123543/1000000)⟩, ⟨456, true, (38727/200000)⟩, ⟨126, true, (130363/1000000)⟩, ⟨279, true, (131931/1000000)⟩, ⟨129, true, (116361/1000000)⟩, ⟨269, true, (4439/31250)⟩, ⟨15, true, (68241/200000)⟩, ⟨13, true, (68241/200000)⟩, ⟨249, true, (44091/62500)⟩, ⟨469, false, (313619/500000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨135, false, (865753/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 8, 11, 13, 15, 16, 20, 25, 27, 28, 44, 45, 47, 48, 49, 51, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [26, 31, 6, 48, 51, 43, 12], ⟨267, true, (1563/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [26, 19, 44, 46, 53, 15, 14], ⟨16, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [26, 40, 11, 47, 12, 39, 32], ⟨679, true, (98581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [26, 11, 46, 47, 18, 6], ⟨269, true, (142051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [24, 35, 41, 21, 18, 17, 51], ⟨17, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 37, 39, 40, 9, 55, 19], ⟨37, true, (361403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [22, 3, 39, 8, 21, 2], ⟨279, true, (4123/31250)⟩⟩, ⟨.polynomial 25, [6, 4], ⟨249, true, (705463/1000000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (705463/1000000)⟩, ⟨279, true, (4123/31250)⟩, ⟨37, true, (361403/1000000)⟩, ⟨17, true, (155249/1000000)⟩, ⟨269, true, (142051/1000000)⟩, ⟨679, true, (98581/1000000)⟩, ⟨16, true, (155249/1000000)⟩, ⟨267, true, (1563/15625)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [57, 6, 46], ⟨13, true, (341249/1000000)⟩⟩, ⟨.polynomial 29, [57, 4, 41], ⟨15, true, (341249/1000000)⟩⟩, ⟨.polynomial 31, [17, 3, 41], ⟨259, true, (348479/1000000)⟩⟩, ⟨.polynomial 2, [16, 22, 63, 3, 33], ⟨29, true, (114131/1000000)⟩⟩, ⟨.polynomial 3, [56, 1, 4, 55, 35], ⟨269, true, (142053/1000000)⟩⟩, ⟨.polynomial 10, [5, 10, 0, 46, 29], ⟨279, true, (131937/1000000)⟩⟩, ⟨.polynomial 37, [55, 9, 50, 8, 54, 62, 35], ⟨47, true, (2934/15625)⟩⟩, ⟨.polynomial 12, [54, 66, 5, 60, 6, 58, 43], ⟨126, true, (130373/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (130373/1000000)⟩, ⟨47, true, (2934/15625)⟩, ⟨279, true, (131937/1000000)⟩, ⟨269, true, (142053/1000000)⟩, ⟨29, true, (114131/1000000)⟩, ⟨259, true, (348479/1000000)⟩, ⟨15, true, (341249/1000000)⟩, ⟨13, true, (341249/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨126, true, (130373/1000000)⟩, ⟨47, true, (2934/15625)⟩, ⟨279, true, (131937/1000000)⟩, ⟨269, true, (142053/1000000)⟩, ⟨29, true, (114131/1000000)⟩, ⟨15, true, (341249/1000000)⟩, ⟨13, true, (341249/1000000)⟩, ⟨249, true, (705463/1000000)⟩, ⟨247, true, (369509/1000000)⟩, ⟨478, true, (103207/1000000)⟩, ⟨24, true, (14647/50000)⟩, ⟨469, false, (313619/500000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 16, 17, 21, 32, 37, 39, 40, 42, 43, 45, 46, 47, 49, 51, 53, 54, 58, 59, 60, 61, 62, 64, 66, 67] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [10, 19, 7, 29, 4, 21, 16], ⟨257, true, (123547/1000000)⟩⟩, ⟨.polynomial 17, [31, 19, 6, 23, 7, 20, 13], ⟨79, true, (130373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [19, 26, 30, 33, 3, 10, 11], ⟨467, true, (33193/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [18, 22, 1, 32, 34, 28, 6], ⟨267, true, (100033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [18, 27, 4, 31, 6, 26, 22], ⟨679, true, (49291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [16, 0, 25, 2, 12, 8], ⟨279, true, (65969/500000)⟩⟩, ⟨.polynomial 25, [2, 1], ⟨249, true, (141093/200000)⟩⟩, ⟨.polynomial 31, [6, 1, 26], ⟨259, true, (69697/200000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (69697/200000)⟩, ⟨249, true, (141093/200000)⟩, ⟨279, true, (65969/500000)⟩, ⟨679, true, (49291/500000)⟩, ⟨267, true, (100033/1000000)⟩, ⟨467, true, (33193/200000)⟩, ⟨79, true, (130373/1000000)⟩, ⟨257, true, (123547/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨259, true, (69697/200000)⟩, ⟨249, true, (141093/200000)⟩, ⟨679, true, (49291/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨245, false, (69/100)⟩, ⟨479, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 19, 21, 28, 33, 34] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 3, [7, 0, 1, 6, 4], ⟨269, true, (71027/500000)⟩⟩, ⟨.polynomial 10, [2, 3, 0, 6, 4], ⟨279, true, (131939/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (131939/1000000)⟩, ⟨269, true, (71027/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-141093/200000),[])]
def factor1 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-131939/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨249, true, (141093/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((141093/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (131939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((131939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(20161/40000)), ((531167/1000000),(865753/1000000)), ((42471/100000),(865753/1000000)), ((531167/1000000),(865753/1000000)), ((2683/5000),(874609/1000000)), ((134077/500000),(635299/1000000)), ((125391/1000000),(441669/1000000)), ((240169/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((366149/500000),1), ((21631/125000),(31657/55000)), ((124121/1000000),(20161/40000)), ((151847/200000),1)]

def cutGroup0 : List Cut := [⟨0,13,true,(151847/200000)⟩, ⟨1,8,true,(240169/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmppmp.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmppmpm
