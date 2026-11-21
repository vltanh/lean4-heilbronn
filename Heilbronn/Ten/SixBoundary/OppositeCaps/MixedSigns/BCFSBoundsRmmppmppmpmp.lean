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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmppmpm

/-! The scalar contradiction of the BC/FS route BoundsRmmppmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmppmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-40454198743/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5277892513/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12683798649/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 1 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6696723129/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 5 7 8 false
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

def seeds : List Endpoint := [⟨189, false, (808299121/1250000000)⟩, ⟨149, false, (2079181429/4000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21178403979/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10731133777/62500000000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (856354709/2500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (551584814151/2200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨34, true, (284379375273/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87580452493/500000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (808299121/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((808299121/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (2079181429/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((2079181429/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (56026910317/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((56026910317/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (11588/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((11588/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (468833/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((468833/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (865753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((865753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (468833/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((468833/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9212427918821/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9212427918821/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12818680693/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12818680693/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109188723053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((2533742273/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (11588/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((11588/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (2533742273/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((2533742273/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (324318865577/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((324318865577/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (837457226401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((837457226401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (374609/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374609/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (3082869601/5500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((3082869601/5500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (324318865577/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((324318865577/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (865753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((865753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (811738316809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((811738316809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (114387337/220000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((114387337/220000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (21178403979/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-21178403979/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (531167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-531167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (10731133777/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-10731133777/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (43973089683/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-43973089683/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (134247/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-134247/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (856354709/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-856354709/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1920818571/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1920818571/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (551584814151/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-551584814151/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (531167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-531167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (284379375273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-284379375273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (87580452493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-87580452493/500000000000))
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1083681/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (8,5,1,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (8,3,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (433/1000) (38/125) (38/125) (1083681/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (433/1000) (188261683191/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (188261683191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-188261683191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.1
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 5 1 0 2 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 3 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [59, 55, 39], ⟨245, true, (72973/250000)⟩⟩, ⟨.polynomial 1, [48, 43, 32], ⟨349, true, (178849/500000)⟩⟩, ⟨.polynomial 2, [80, 52, 78, 54, 11], ⟨29, true, (108047/1000000)⟩⟩, ⟨.polynomial 3, [62, 56, 60, 58, 16], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [78, 50, 74, 53, 27], ⟨358, true, (26749/250000)⟩⟩, ⟨.polynomial 5, [80, 49, 77, 53, 26], ⟨346, true, (103821/1000000)⟩⟩, ⟨.polynomial 6, [80, 50, 78, 51, 27], ⟨356, true, (76157/500000)⟩⟩, ⟨.polynomial 7, [80, 2, 77, 52, 29], ⟨138, true, (25707/125000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (25707/125000)⟩, ⟨356, true, (76157/500000)⟩, ⟨346, true, (103821/1000000)⟩, ⟨358, true, (26749/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (108047/1000000)⟩, ⟨349, true, (178849/500000)⟩, ⟨245, true, (72973/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 44, 65, 45, 21], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [57, 46, 55, 49, 16], ⟨148, true, (14257/100000)⟩⟩, ⟨.polynomial 10, [84, 40, 78, 55, 27], ⟨357, true, (76157/500000)⟩⟩, ⟨.polynomial 11, [71, 41, 67, 46, 13], ⟨127, true, (136569/1000000)⟩⟩, ⟨.polynomial 12, [82, 49, 79, 58, 17], ⟨48, true, (105077/1000000)⟩⟩, ⟨.polynomial 13, [75, 4, 63, 59, 16], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [11, 48, 79, 71, 32], ⟨129, true, (22613/200000)⟩⟩, ⟨.polynomial 15, [76, 40, 65, 57, 18], ⟨279, true, (131143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (131143/1000000)⟩, ⟨129, true, (22613/200000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (105077/1000000)⟩, ⟨127, true, (136569/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 82, 56, 87, 64, 84, 22], ⟨47, true, (9473/62500)⟩⟩, ⟨.polynomial 17, [90, 72, 61, 96, 89, 73, 32], ⟨16, true, (19981/200000)⟩⟩, ⟨.polynomial 18, [63, 95, 87, 81, 91, 73, 40], ⟨126, true, (116999/1000000)⟩⟩, ⟨.polynomial 19, [52, 16, 83, 76, 6, 15, 27], ⟨46, true, (100893/1000000)⟩⟩, ⟨.polynomial 20, [55, 70, 52, 5, 10, 4, 31], ⟨178, true, (669/6250)⟩⟩, ⟨.polynomial 21, [20, 65, 76, 69, 80, 66, 35], ⟨456, true, (36211/200000)⟩⟩, ⟨.polynomial 22, [77, 14, 73, 67, 76, 66, 36], ⟨568, true, (72823/500000)⟩⟩, ⟨.polynomial 23, [49, 86, 73, 67, 8, 66, 32], ⟨369, true, (60301/500000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (60301/500000)⟩, ⟨568, true, (72823/500000)⟩, ⟨456, true, (36211/200000)⟩, ⟨178, true, (669/6250)⟩, ⟨46, true, (100893/1000000)⟩, ⟨126, true, (116999/1000000)⟩, ⟨16, true, (19981/200000)⟩, ⟨47, true, (9473/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 72, 65, 59, 66, 14, 25], ⟨378, true, (1541/10000)⟩⟩, ⟨.polynomial 25, [105, 53, 82, 93, 22, 63, 43], ⟨257, true, (2401/20000)⟩⟩, ⟨.polynomial 26, [100, 53, 95, 68, 99, 54, 32], ⟨79, true, (116999/1000000)⟩⟩, ⟨.polynomial 27, [104, 7, 86], ⟨24, true, (286893/1000000)⟩⟩, ⟨.polynomial 28, [100, 8, 22], ⟨34, true, (148857/500000)⟩⟩, ⟨.polynomial 29, [101, 11, 73], ⟨13, true, (57181/200000)⟩⟩, ⟨.polynomial 30, [13, 3, 61], ⟨49, true, (361567/1000000)⟩⟩, ⟨.polynomial 31, [99, 4, 59], ⟨59, true, (302999/1000000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (302999/1000000)⟩, ⟨49, true, (361567/1000000)⟩, ⟨13, true, (57181/200000)⟩, ⟨34, true, (148857/500000)⟩, ⟨24, true, (286893/1000000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨257, true, (2401/20000)⟩, ⟨378, true, (1541/10000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (302999/1000000)⟩, ⟨49, true, (361567/1000000)⟩, ⟨13, true, (57181/200000)⟩, ⟨34, true, (148857/500000)⟩, ⟨24, true, (286893/1000000)⟩, ⟨79, true, (116999/1000000)⟩, ⟨257, true, (2401/20000)⟩, ⟨378, true, (1541/10000)⟩, ⟨369, true, (60301/500000)⟩, ⟨568, true, (72823/500000)⟩, ⟨456, true, (36211/200000)⟩, ⟨178, true, (669/6250)⟩, ⟨126, true, (116999/1000000)⟩, ⟨16, true, (19981/200000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (22613/200000)⟩, ⟨248, true, (21567/200000)⟩, ⟨127, true, (136569/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨148, true, (14257/100000)⟩, ⟨356, true, (76157/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (108047/1000000)⟩, ⟨349, true, (178849/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 22, 25, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 66, 67, 68, 69, 72, 74, 76, 77, 78, 80, 81, 82, 83, 87, 89, 91, 94, 95, 96, 97, 100, 101, 104, 106, 108, 109, 110, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 66, 20], ⟨235, true, (169157/500000)⟩⟩, ⟨.polynomial 33, [71, 22, 9], ⟨239, true, (68949/200000)⟩⟩, ⟨.polynomial 34, [70, 68, 12], ⟨245, true, (73411/200000)⟩⟩, ⟨.polynomial 35, [69, 68, 12], ⟨258, true, (165823/500000)⟩⟩, ⟨.polynomial 36, [10, 18, 53], ⟨259, true, (344193/1000000)⟩⟩, ⟨.polynomial 37, [12, 63, 52], ⟨389, true, (3401/10000)⟩⟩, ⟨.polynomial 38, [17, 54, 53], ⟨189, true, (3663/12500)⟩⟩, ⟨.polynomial 39, [6, 43], ⟨234, true, (881/8000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (881/8000)⟩, ⟨189, true, (3663/12500)⟩, ⟨389, true, (3401/10000)⟩, ⟨259, true, (344193/1000000)⟩, ⟨258, true, (165823/500000)⟩, ⟨245, true, (73411/200000)⟩, ⟨239, true, (68949/200000)⟩, ⟨235, true, (169157/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 67, 21, 83, 11, 70], ⟨346, true, (26433/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 58, 14, 82, 13, 6, 76], ⟨247, true, (179861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 59, 15, 83, 88, 76, 31], ⟨267, true, (24617/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [50, 60, 16, 84, 88, 7, 75], ⟨278, true, (347997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 32, 78, 82, 91, 14, 86], ⟨16, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [50, 72, 25, 83, 10, 76, 70], ⟨456, true, (9419/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 73, 26, 84, 30, 75, 33], ⟨468, true, (51117/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [52, 74, 27, 85, 82, 38, 68], ⟨469, true, (44087/125000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (44087/125000)⟩, ⟨468, true, (51117/500000)⟩, ⟨456, true, (9419/50000)⟩, ⟨16, true, (70257/500000)⟩, ⟨278, true, (347997/1000000)⟩, ⟨267, true, (24617/250000)⟩, ⟨247, true, (179861/500000)⟩, ⟨346, true, (26433/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 75, 28, 86, 30, 74, 64], ⟨679, true, (24617/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 76, 29, 87, 81, 11, 10], ⟨689, true, (359017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [54, 4, 84, 86, 40, 19, 18], ⟨69, true, (168493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [55, 5, 85, 87, 86, 14], ⟨269, true, (13993/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 4, 0, 88, 89, 81, 14], ⟨368, true, (29809/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 73, 35, 11, 90, 82, 15], ⟨378, true, (194483/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [55, 73, 39, 28, 38, 78, 41], ⟨478, true, (20387/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 5, 3, 88, 20, 79, 78], ⟨456, true, (205333/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (205333/1000000)⟩, ⟨478, true, (20387/200000)⟩, ⟨378, true, (194483/1000000)⟩, ⟨368, true, (29809/250000)⟩, ⟨269, true, (13993/100000)⟩, ⟨69, true, (168493/1000000)⟩, ⟨689, true, (359017/1000000)⟩, ⟨679, true, (24617/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 71, 38, 12, 21, 80, 79], ⟨457, true, (61049/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 74, 83, 43, 27, 99, 97], ⟨17, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [52, 73, 84, 4, 18, 42, 60], ⟨247, false, (152599/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [53, 74, 85, 5, 25, 91], ⟨279, true, (35001/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 79, 82, 3, 31, 104, 30], ⟨37, true, (5134/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 80, 83, 4, 20, 49, 88], ⟨367, true, (104959/1000000)⟩⟩, ⟨.polynomial 40, [106, 73], ⟨58, true, (128213/500000)⟩⟩, ⟨.polynomial 41, [20, 14], ⟨249, true, (351893/500000)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (351893/500000)⟩, ⟨58, true, (128213/500000)⟩, ⟨367, true, (104959/1000000)⟩, ⟨37, true, (5134/15625)⟩, ⟨279, true, (35001/250000)⟩, ⟨247, false, (152599/250000)⟩, ⟨17, true, (70257/500000)⟩, ⟨457, true, (61049/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨249, true, (351893/500000)⟩, ⟨58, true, (128213/500000)⟩, ⟨367, true, (104959/1000000)⟩, ⟨37, true, (5134/15625)⟩, ⟨279, true, (35001/250000)⟩, ⟨247, false, (152599/250000)⟩, ⟨17, true, (70257/500000)⟩, ⟨457, true, (61049/500000)⟩, ⟨456, true, (205333/1000000)⟩, ⟨478, true, (20387/200000)⟩, ⟨378, true, (194483/1000000)⟩, ⟨368, true, (29809/250000)⟩, ⟨269, true, (13993/100000)⟩, ⟨69, true, (168493/1000000)⟩, ⟨689, true, (359017/1000000)⟩, ⟨679, true, (24617/250000)⟩, ⟨468, true, (51117/500000)⟩, ⟨16, true, (70257/500000)⟩, ⟨267, true, (24617/250000)⟩, ⟨247, true, (179861/500000)⟩, ⟨189, true, (3663/12500)⟩, ⟨24, true, (286893/1000000)⟩, ⟨257, true, (2401/20000)⟩, ⟨369, true, (60301/500000)⟩, ⟨129, true, (22613/200000)⟩, ⟨248, true, (21567/200000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 25, 36, 38, 40, 47, 48, 50, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [18, 15], ⟨289, true, (351893/500000)⟩⟩, ⟨.polynomial 43, [75, 18, 62], ⟨13, true, (163257/500000)⟩⟩, ⟨.polynomial 44, [76, 73, 13], ⟨38, true, (76309/250000)⟩⟩, ⟨.polynomial 45, [76, 9, 57], ⟨15, true, (163257/500000)⟩⟩, ⟨.polynomial 46, [74, 22, 6], ⟨237, true, (296427/1000000)⟩⟩, ⟨.polynomial 47, [75, 17, 28], ⟨239, true, (88383/250000)⟩⟩, ⟨.polynomial 0, [74, 73, 14], ⟨245, true, (391333/1000000)⟩⟩, ⟨.polynomial 48, [29, 11, 59], ⟨259, true, (176527/500000)⟩⟩]
def state8 : List Endpoint := [⟨259, true, (176527/500000)⟩, ⟨245, true, (391333/1000000)⟩, ⟨239, true, (88383/250000)⟩, ⟨237, true, (296427/1000000)⟩, ⟨15, true, (163257/500000)⟩, ⟨38, true, (76309/250000)⟩, ⟨13, true, (163257/500000)⟩, ⟨289, true, (351893/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [18, 68, 58], ⟨389, true, (380483/1000000)⟩⟩, ⟨.polynomial 50, [16, 66, 63], ⟨145, true, (154049/500000)⟩⟩, ⟨.polynomial 2, [88, 9, 86, 34, 46], ⟨29, true, (57909/500000)⟩⟩, ⟨.polynomial 3, [79, 3, 11, 78, 50], ⟨269, true, (142443/1000000)⟩⟩, ⟨.polynomial 8, [37, 70, 12, 71, 51], ⟨489, true, (6837/62500)⟩⟩, ⟨.polynomial 9, [77, 72, 76, 3, 47], ⟨148, true, (74171/500000)⟩⟩, ⟨.polynomial 12, [11, 73, 15, 77, 46], ⟨48, true, (55707/500000)⟩⟩, ⟨.polynomial 13, [84, 2, 14, 78, 45], ⟨248, true, (54801/500000)⟩⟩]
def state9 : List Endpoint := [⟨248, true, (54801/500000)⟩, ⟨48, true, (55707/500000)⟩, ⟨148, true, (74171/500000)⟩, ⟨489, true, (6837/62500)⟩, ⟨269, true, (142443/1000000)⟩, ⟨29, true, (57909/500000)⟩, ⟨145, true, (154049/500000)⟩, ⟨389, true, (380483/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [5, 72, 88, 16, 60], ⟨129, true, (5837/50000)⟩⟩, ⟨.polynomial 15, [11, 67, 16, 77, 47], ⟨279, true, (35627/250000)⟩⟩, ⟨.polynomial 51, [2, 31, 5, 95, 18, 89, 53], ⟨46, true, (53713/500000)⟩⟩, ⟨.polynomial 16, [84, 25, 9, 22, 83, 92, 52], ⟨47, true, (46489/250000)⟩⟩, ⟨.polynomial 18, [82, 97, 16, 90, 18, 87, 68], ⟨126, true, (127207/1000000)⟩⟩, ⟨.polynomial 20, [78, 20, 30, 4, 7, 3, 58], ⟨178, true, (112449/1000000)⟩⟩, ⟨.polynomial 52, [6, 45, 9, 92, 22, 33, 57], ⟨346, true, (61257/500000)⟩⟩, ⟨.polynomial 23, [43, 93, 22, 84, 6, 34, 59], ⟨369, true, (127313/1000000)⟩⟩]
def state10 : List Endpoint := [⟨369, true, (127313/1000000)⟩, ⟨346, true, (61257/500000)⟩, ⟨178, true, (112449/1000000)⟩, ⟨126, true, (127207/1000000)⟩, ⟨47, true, (46489/250000)⟩, ⟨46, true, (53713/500000)⟩, ⟨279, true, (35627/250000)⟩, ⟨129, true, (5837/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [93, 79, 15, 43, 18, 33, 59], ⟨347, true, (103641/500000)⟩⟩, ⟨.polynomial 25, [46, 77, 25, 98, 14, 32, 69], ⟨257, true, (126901/1000000)⟩⟩, ⟨.polynomial 54, [19, 40, 84, 92, 18, 42, 63], ⟨568, true, (6609/31250)⟩⟩, ⟨.polynomial 26, [102, 78, 23, 87, 25, 79, 60], ⟨79, true, (127207/1000000)⟩⟩, ⟨.polynomial 27, [105, 9, 96], ⟨24, true, (146713/500000)⟩⟩, ⟨.polynomial 28, [103, 10, 6], ⟨34, true, (16147/50000)⟩⟩, ⟨.polynomial 30, [10, 2, 85], ⟨49, true, (406163/1000000)⟩⟩, ⟨.polynomial 31, [104, 3, 83], ⟨59, true, (313207/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (313207/1000000)⟩, ⟨49, true, (406163/1000000)⟩, ⟨34, true, (16147/50000)⟩, ⟨24, true, (146713/500000)⟩, ⟨79, true, (127207/1000000)⟩, ⟨568, true, (6609/31250)⟩, ⟨257, true, (126901/1000000)⟩, ⟨347, true, (103641/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [102, 20, 8], ⟨239, true, (90689/250000)⟩⟩, ⟨.polynomial 35, [100, 99, 6], ⟨258, true, (24843/62500)⟩⟩, ⟨.polynomial 36, [8, 16, 86], ⟨259, true, (362409/1000000)⟩⟩, ⟨.polynomial 55, [10, 95, 90], ⟨349, true, (196641/500000)⟩⟩, ⟨.polynomial 38, [14, 87, 86], ⟨189, true, (298449/1000000)⟩⟩, ⟨.polynomial 56, [32, 42], ⟨234, true, (119557/1000000)⟩⟩, ⟨.polynomial 57, [28], ⟨134, false, (345951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 100, 56, 113, 24, 102, 25], ⟨468, true, (51787/500000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (51787/500000)⟩, ⟨134, false, (345951/500000)⟩, ⟨234, true, (119557/1000000)⟩, ⟨189, true, (298449/1000000)⟩, ⟨349, true, (196641/500000)⟩, ⟨259, true, (362409/1000000)⟩, ⟨258, true, (24843/62500)⟩, ⟨239, true, (90689/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (51787/500000)⟩, ⟨134, false, (345951/500000)⟩, ⟨234, true, (119557/1000000)⟩, ⟨189, true, (298449/1000000)⟩, ⟨349, true, (196641/500000)⟩, ⟨259, true, (362409/1000000)⟩, ⟨258, true, (24843/62500)⟩, ⟨239, true, (90689/250000)⟩, ⟨59, true, (313207/1000000)⟩, ⟨49, true, (406163/1000000)⟩, ⟨34, true, (16147/50000)⟩, ⟨24, true, (146713/500000)⟩, ⟨79, true, (127207/1000000)⟩, ⟨257, true, (126901/1000000)⟩, ⟨369, true, (127313/1000000)⟩, ⟨346, true, (61257/500000)⟩, ⟨126, true, (127207/1000000)⟩, ⟨279, true, (35627/250000)⟩, ⟨129, true, (5837/50000)⟩, ⟨248, true, (54801/500000)⟩, ⟨48, true, (55707/500000)⟩, ⟨148, true, (74171/500000)⟩, ⟨269, true, (142443/1000000)⟩, ⟨29, true, (57909/500000)⟩, ⟨389, true, (380483/1000000)⟩, ⟨245, true, (391333/1000000)⟩, ⟨15, true, (163257/500000)⟩, ⟨13, true, (163257/500000)⟩, ⟨289, true, (351893/500000)⟩, ⟨249, true, (351893/500000)⟩, ⟨17, true, (70257/500000)⟩, ⟨456, true, (205333/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 22, 23, 24, 25, 26, 28, 29, 31, 33, 36, 38, 39, 40, 46, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [49, 60, 30, 79, 20, 65, 21], ⟨478, true, (51787/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [49, 59, 13, 80, 12, 26, 30], ⟨247, true, (371463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 60, 14, 81, 85, 75, 24], ⟨267, true, (100089/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [51, 61, 15, 82, 85, 9, 31], ⟨278, true, (363141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [51, 37, 77, 80, 88, 31, 30], ⟨16, true, (37891/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 72, 21, 81, 34, 9, 67], ⟨469, true, (90579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 73, 22, 82, 23, 72, 63], ⟨679, true, (50049/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [53, 74, 23, 83, 35, 31, 10], ⟨689, true, (372653/1000000)⟩⟩]
def state13 : List Endpoint := [⟨689, true, (372653/1000000)⟩, ⟨679, true, (50049/500000)⟩, ⟨469, true, (90579/250000)⟩, ⟨16, true, (37891/250000)⟩, ⟨278, true, (363141/1000000)⟩, ⟨267, true, (100089/1000000)⟩, ⟨247, true, (371463/1000000)⟩, ⟨478, true, (51787/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [53, 39, 81, 82, 31, 17, 16], ⟨69, true, (45389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 40, 82, 83, 38, 14], ⟨269, true, (17963/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 4, 0, 84, 85, 79, 34], ⟨368, true, (30881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 72, 28, 9, 86, 80, 35], ⟨378, true, (107461/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 4, 2, 84, 37, 77, 76], ⟨456, true, (219929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 69, 30, 9, 38, 78, 77], ⟨457, true, (31169/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 72, 80, 46, 41, 40, 92], ⟨17, true, (37891/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [51, 71, 81, 3, 17, 34, 58], ⟨247, false, (304443/500000)⟩⟩]
def state14 : List Endpoint := [⟨247, false, (304443/500000)⟩, ⟨17, true, (37891/250000)⟩, ⟨457, true, (31169/250000)⟩, ⟨456, true, (219929/1000000)⟩, ⟨378, true, (107461/500000)⟩, ⟨368, true, (30881/250000)⟩, ⟨269, true, (17963/125000)⟩, ⟨69, true, (45389/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 72, 82, 4, 23, 44], ⟨279, true, (143751/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 77, 80, 3, 27, 98, 44], ⟨37, true, (358299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 78, 81, 4, 33, 51, 85], ⟨367, true, (3367/31250)⟩⟩, ⟨.polynomial 58, [25, 74], ⟨58, true, (285749/1000000)⟩⟩, ⟨.polynomial 59, [44, 54], ⟨138, true, (123731/500000)⟩⟩, ⟨.polynomial 41, [18, 14], ⟨249, true, (707037/1000000)⟩⟩, ⟨.polynomial 42, [19, 15], ⟨289, true, (707037/1000000)⟩⟩, ⟨.polynomial 43, [103, 18, 90], ⟨13, true, (84391/250000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (84391/250000)⟩, ⟨289, true, (707037/1000000)⟩, ⟨249, true, (707037/1000000)⟩, ⟨138, true, (123731/500000)⟩, ⟨58, true, (285749/1000000)⟩, ⟨367, true, (3367/31250)⟩, ⟨37, true, (358299/1000000)⟩, ⟨279, true, (143751/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [104, 101, 13], ⟨38, true, (77381/250000)⟩⟩, ⟨.polynomial 45, [104, 10, 85], ⟨15, true, (84391/250000)⟩⟩, ⟨.polynomial 46, [102, 23, 7], ⟨237, true, (300833/1000000)⟩⟩, ⟨.polynomial 47, [103, 17, 41], ⟨239, true, (364017/1000000)⟩⟩, ⟨.polynomial 0, [102, 101, 15], ⟨245, true, (405929/1000000)⟩⟩, ⟨.polynomial 48, [42, 12, 87], ⟨259, true, (90913/250000)⟩⟩, ⟨.polynomial 49, [18, 96, 86], ⟨389, true, (200461/500000)⟩⟩, ⟨.polynomial 50, [17, 94, 91], ⟨145, true, (77669/250000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (77669/250000)⟩, ⟨389, true, (200461/500000)⟩, ⟨259, true, (90913/250000)⟩, ⟨245, true, (405929/1000000)⟩, ⟨239, true, (364017/1000000)⟩, ⟨237, true, (300833/1000000)⟩, ⟨15, true, (84391/250000)⟩, ⟨38, true, (77381/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨145, true, (77669/250000)⟩, ⟨389, true, (200461/500000)⟩, ⟨259, true, (90913/250000)⟩, ⟨245, true, (405929/1000000)⟩, ⟨239, true, (364017/1000000)⟩, ⟨237, true, (300833/1000000)⟩, ⟨15, true, (84391/250000)⟩, ⟨38, true, (77381/250000)⟩, ⟨13, true, (84391/250000)⟩, ⟨289, true, (707037/1000000)⟩, ⟨249, true, (707037/1000000)⟩, ⟨138, true, (123731/500000)⟩, ⟨58, true, (285749/1000000)⟩, ⟨37, true, (358299/1000000)⟩, ⟨247, false, (304443/500000)⟩, ⟨17, true, (37891/250000)⟩, ⟨457, true, (31169/250000)⟩, ⟨456, true, (219929/1000000)⟩, ⟨368, true, (30881/250000)⟩, ⟨69, true, (45389/250000)⟩, ⟨689, true, (372653/1000000)⟩, ⟨16, true, (37891/250000)⟩, ⟨247, true, (371463/1000000)⟩, ⟨478, true, (51787/500000)⟩, ⟨468, true, (51787/500000)⟩, ⟨134, false, (345951/500000)⟩, ⟨189, true, (298449/1000000)⟩, ⟨24, true, (146713/500000)⟩, ⟨369, true, (127313/1000000)⟩, ⟨129, true, (5837/50000)⟩, ⟨248, true, (54801/500000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 23, 24, 27, 30, 31, 32, 33, 35, 43, 46, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 2, [80, 9, 78, 29, 41], ⟨29, true, (117403/1000000)⟩⟩, ⟨.polynomial 3, [71, 3, 11, 70, 45], ⟨269, true, (14431/100000)⟩⟩, ⟨.polynomial 60, [72, 11, 32, 0, 44], ⟨268, true, (9313/100000)⟩⟩, ⟨.polynomial 61, [71, 14, 69, 68, 28], ⟨358, true, (119409/1000000)⟩⟩, ⟨.polynomial 8, [34, 65, 14, 66, 48], ⟨489, true, (27517/250000)⟩⟩, ⟨.polynomial 9, [72, 67, 71, 5, 44], ⟨148, true, (74427/500000)⟩⟩, ⟨.polynomial 62, [14, 6, 12, 73, 44], ⟨14, true, (292589/1000000)⟩⟩, ⟨.polynomial 12, [14, 69, 19, 73, 44], ⟨48, true, (118081/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (118081/1000000)⟩, ⟨14, true, (292589/1000000)⟩, ⟨148, true, (74427/500000)⟩, ⟨489, true, (27517/250000)⟩, ⟨358, true, (119409/1000000)⟩, ⟨268, true, (9313/100000)⟩, ⟨269, true, (14431/100000)⟩, ⟨29, true, (117403/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [79, 3, 17, 74, 43], ⟨248, true, (110131/1000000)⟩⟩, ⟨.polynomial 14, [8, 68, 83, 19, 58], ⟨129, true, (117629/1000000)⟩⟩, ⟨.polynomial 15, [14, 64, 19, 73, 45], ⟨279, true, (144359/1000000)⟩⟩, ⟨.polynomial 63, [21, 65, 0, 6, 51], ⟨479, true, (93213/1000000)⟩⟩, ⟨.polynomial 51, [3, 31, 7, 91, 22, 85, 52], ⟨46, true, (109587/1000000)⟩⟩, ⟨.polynomial 16, [81, 28, 13, 26, 80, 88, 51], ⟨47, true, (99657/500000)⟩⟩, ⟨.polynomial 18, [79, 93, 20, 86, 22, 83, 67], ⟨126, true, (129581/1000000)⟩⟩, ⟨.polynomial 20, [75, 24, 38, 5, 9, 4, 57], ⟨178, true, (22703/200000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (22703/200000)⟩, ⟨126, true, (129581/1000000)⟩, ⟨47, true, (99657/500000)⟩, ⟨46, true, (109587/1000000)⟩, ⟨479, true, (93213/1000000)⟩, ⟨279, true, (144359/1000000)⟩, ⟨129, true, (117629/1000000)⟩, ⟨248, true, (110131/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [7, 44, 11, 88, 26, 34, 56], ⟨346, true, (127407/1000000)⟩⟩, ⟨.polynomial 23, [43, 89, 26, 81, 7, 35, 58], ⟨369, true, (32251/250000)⟩⟩, ⟨.polynomial 64, [95, 12, 14, 11, 25, 18, 43], ⟨58, true, (243/800)⟩⟩, ⟨.polynomial 53, [90, 7, 20, 41, 23, 42, 59], ⟨347, true, (8919/40000)⟩⟩, ⟨.polynomial 25, [47, 76, 30, 95, 19, 36, 69], ⟨257, true, (6429/50000)⟩⟩, ⟨.polynomial 54, [24, 41, 82, 18, 23, 45, 63], ⟨568, true, (112799/500000)⟩⟩, ⟨.polynomial 26, [99, 77, 28, 85, 30, 78, 60], ⟨79, true, (129581/1000000)⟩⟩, ⟨.polynomial 27, [102, 10, 93], ⟨24, true, (295587/1000000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (295587/1000000)⟩, ⟨79, true, (129581/1000000)⟩, ⟨568, true, (112799/500000)⟩, ⟨257, true, (6429/50000)⟩, ⟨347, true, (8919/40000)⟩, ⟨58, true, (243/800)⟩, ⟨369, true, (32251/250000)⟩, ⟨346, true, (127407/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 65, [103, 97, 21], ⟨28, true, (27913/100000)⟩⟩, ⟨.polynomial 28, [101, 12, 8], ⟨34, true, (164997/500000)⟩⟩, ⟨.polynomial 30, [12, 3, 14], ⟨49, true, (105527/250000)⟩⟩, ⟨.polynomial 31, [102, 4, 83], ⟨59, true, (315581/1000000)⟩⟩, ⟨.polynomial 33, [100, 26, 10], ⟨239, true, (183157/500000)⟩⟩, ⟨.polynomial 35, [98, 26, 7], ⟨258, true, (25733/62500)⟩⟩, ⟨.polynomial 36, [9, 19, 86], ⟨259, true, (365939/1000000)⟩⟩, ⟨.polynomial 55, [11, 94, 19], ⟨349, true, (102297/250000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (102297/250000)⟩, ⟨259, true, (365939/1000000)⟩, ⟨258, true, (25733/62500)⟩, ⟨239, true, (183157/500000)⟩, ⟨59, true, (315581/1000000)⟩, ⟨49, true, (105527/250000)⟩, ⟨34, true, (164997/500000)⟩, ⟨28, true, (27913/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 66, [92, 20, 87], ⟨149, true, (279213/1000000)⟩⟩, ⟨.polynomial 38, [17, 88, 87], ⟨189, true, (59903/200000)⟩⟩, ⟨.polynomial 56, [39, 48], ⟨234, true, (60889/500000)⟩⟩, ⟨.polynomial 57, [35], ⟨134, false, (172331/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 100, 57, 112, 28, 102, 30], ⟨468, true, (26151/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 95, 52, 112, 29, 99, 31], ⟨478, true, (26151/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 94, 15, 113, 14, 41, 48], ⟨247, true, (376623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [86, 95, 16, 114, 118, 108, 37], ⟨267, true, (25089/250000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (25089/250000)⟩, ⟨247, true, (376623/1000000)⟩, ⟨478, true, (26151/250000)⟩, ⟨468, true, (26151/250000)⟩, ⟨134, false, (172331/250000)⟩, ⟨234, true, (60889/500000)⟩, ⟨189, true, (59903/200000)⟩, ⟨149, true, (279213/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨267, true, (25089/250000)⟩, ⟨247, true, (376623/1000000)⟩, ⟨478, true, (26151/250000)⟩, ⟨468, true, (26151/250000)⟩, ⟨134, false, (172331/250000)⟩, ⟨234, true, (60889/500000)⟩, ⟨189, true, (59903/200000)⟩, ⟨149, true, (279213/1000000)⟩, ⟨349, true, (102297/250000)⟩, ⟨259, true, (365939/1000000)⟩, ⟨258, true, (25733/62500)⟩, ⟨239, true, (183157/500000)⟩, ⟨59, true, (315581/1000000)⟩, ⟨49, true, (105527/250000)⟩, ⟨34, true, (164997/500000)⟩, ⟨28, true, (27913/100000)⟩, ⟨24, true, (295587/1000000)⟩, ⟨79, true, (129581/1000000)⟩, ⟨257, true, (6429/50000)⟩, ⟨58, true, (243/800)⟩, ⟨369, true, (32251/250000)⟩, ⟨346, true, (127407/1000000)⟩, ⟨126, true, (129581/1000000)⟩, ⟨479, true, (93213/1000000)⟩, ⟨279, true, (144359/1000000)⟩, ⟨129, true, (117629/1000000)⟩, ⟨248, true, (110131/1000000)⟩, ⟨29, true, (117403/1000000)⟩, ⟨389, true, (200461/500000)⟩, ⟨245, true, (405929/1000000)⟩, ⟨15, true, (84391/250000)⟩, ⟨13, true, (84391/250000)⟩, ⟨289, true, (707037/1000000)⟩, ⟨249, true, (707037/1000000)⟩, ⟨456, true, (219929/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 28, 29, 30, 31, 39, 41, 43, 46, 48, 49, 50, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [51, 60, 17, 78, 15, 10, 32], ⟨278, true, (366971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [51, 37, 73, 76, 83, 32, 31], ⟨16, true, (4823/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 69, 24, 77, 35, 10, 9], ⟨469, true, (183259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 70, 25, 78, 27, 69, 62], ⟨679, true, (100363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [53, 71, 26, 79, 36, 32, 10], ⟨689, true, (189101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [53, 39, 77, 78, 32, 18, 17], ⟨69, true, (92591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 40, 78, 79, 39, 15], ⟨269, true, (72309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [53, 4, 0, 80, 33, 39], ⟨268, true, (11657/125000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (11657/125000)⟩, ⟨269, true, (72309/500000)⟩, ⟨69, true, (92591/500000)⟩, ⟨689, true, (189101/500000)⟩, ⟨679, true, (100363/1000000)⟩, ⟨469, true, (183259/500000)⟩, ⟨16, true, (4823/31250)⟩, ⟨278, true, (366971/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 5, 1, 81, 82, 77, 36], ⟨368, true, (62847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 32, 33, 10, 83, 78, 37], ⟨378, true, (56351/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 5, 3, 2, 39, 75, 74], ⟨456, true, (228121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 69, 35, 10, 40, 76, 75], ⟨457, true, (63113/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 72, 78, 47, 43, 42, 89], ⟨17, true, (4823/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [52, 71, 79, 3, 18, 39, 59], ⟨247, false, (152129/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [53, 72, 80, 4, 25, 46], ⟨279, true, (144669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 77, 78, 3, 29, 95, 46], ⟨37, true, (91273/250000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (91273/250000)⟩, ⟨279, true, (144669/1000000)⟩, ⟨247, false, (152129/250000)⟩, ⟨17, true, (4823/31250)⟩, ⟨457, true, (63113/500000)⟩, ⟨456, true, (228121/1000000)⟩, ⟨378, true, (56351/250000)⟩, ⟨368, true, (62847/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 78, 79, 4, 37, 52, 83], ⟨367, true, (27139/250000)⟩⟩, ⟨.polynomial 59, [45, 54], ⟨138, true, (52151/200000)⟩⟩, ⟨.polynomial 41, [18, 14], ⟨249, true, (707569/1000000)⟩⟩, ⟨.polynomial 42, [19, 15], ⟨289, true, (707569/1000000)⟩⟩, ⟨.polynomial 67, [101, 96, 12], ⟨28, true, (34907/125000)⟩⟩, ⟨.polynomial 43, [100, 19, 88], ⟨13, true, (21271/62500)⟩⟩, ⟨.polynomial 44, [101, 98, 13], ⟨38, true, (155847/500000)⟩⟩, ⟨.polynomial 45, [101, 10, 85], ⟨15, true, (21271/62500)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (21271/62500)⟩, ⟨38, true, (155847/500000)⟩, ⟨13, true, (21271/62500)⟩, ⟨28, true, (34907/125000)⟩, ⟨289, true, (707569/1000000)⟩, ⟨249, true, (707569/1000000)⟩, ⟨138, true, (52151/200000)⟩, ⟨367, true, (27139/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [99, 24, 7], ⟨237, true, (37739/125000)⟩⟩, ⟨.polynomial 47, [100, 18, 45], ⟨239, true, (183311/500000)⟩⟩, ⟨.polynomial 0, [99, 98, 15], ⟨245, true, (414121/1000000)⟩⟩, ⟨.polynomial 48, [45, 12, 87], ⟨259, true, (366249/1000000)⟩⟩, ⟨.polynomial 49, [18, 94, 86], ⟨389, true, (102851/250000)⟩⟩, ⟨.polynomial 50, [17, 92, 91], ⟨145, true, (156113/500000)⟩⟩, ⟨.polynomial 2, [112, 10, 9, 55, 75], ⟨29, true, (58897/500000)⟩⟩, ⟨.polynomial 3, [104, 3, 12, 103, 79], ⟨269, true, (144731/1000000)⟩⟩]
def state25 : List Endpoint := [⟨269, true, (144731/1000000)⟩, ⟨29, true, (58897/500000)⟩, ⟨145, true, (156113/500000)⟩, ⟨389, true, (102851/250000)⟩, ⟨259, true, (366249/1000000)⟩, ⟨245, true, (414121/1000000)⟩, ⟨239, true, (183311/500000)⟩, ⟨237, true, (37739/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨269, true, (144731/1000000)⟩, ⟨29, true, (58897/500000)⟩, ⟨145, true, (156113/500000)⟩, ⟨389, true, (102851/250000)⟩, ⟨259, true, (366249/1000000)⟩, ⟨245, true, (414121/1000000)⟩, ⟨239, true, (183311/500000)⟩, ⟨237, true, (37739/125000)⟩, ⟨15, true, (21271/62500)⟩, ⟨38, true, (155847/500000)⟩, ⟨13, true, (21271/62500)⟩, ⟨289, true, (707569/1000000)⟩, ⟨249, true, (707569/1000000)⟩, ⟨138, true, (52151/200000)⟩, ⟨37, true, (91273/250000)⟩, ⟨247, false, (152129/250000)⟩, ⟨17, true, (4823/31250)⟩, ⟨457, true, (63113/500000)⟩, ⟨456, true, (228121/1000000)⟩, ⟨368, true, (62847/500000)⟩, ⟨69, true, (92591/500000)⟩, ⟨689, true, (189101/500000)⟩, ⟨16, true, (4823/31250)⟩, ⟨247, true, (376623/1000000)⟩, ⟨478, true, (26151/250000)⟩, ⟨468, true, (26151/250000)⟩, ⟨134, false, (172331/250000)⟩, ⟨189, true, (59903/200000)⟩, ⟨149, true, (279213/1000000)⟩, ⟨34, true, (164997/500000)⟩, ⟨24, true, (295587/1000000)⟩, ⟨58, true, (243/800)⟩, ⟨369, true, (32251/250000)⟩, ⟨248, true, (110131/1000000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 23, 26, 27, 30, 33, 34, 35, 36, 38, 39, 46, 48, 51, 52, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [71, 11, 33, 0, 44], ⟨268, true, (93327/1000000)⟩⟩, ⟨.polynomial 61, [70, 14, 68, 67, 27], ⟨358, true, (30611/250000)⟩⟩, ⟨.polynomial 8, [35, 64, 14, 65, 48], ⟨489, true, (110211/1000000)⟩⟩, ⟨.polynomial 9, [71, 66, 70, 5, 44], ⟨148, true, (149161/1000000)⟩⟩, ⟨.polynomial 62, [14, 6, 12, 72, 44], ⟨14, true, (295601/1000000)⟩⟩, ⟨.polynomial 12, [14, 68, 36, 72, 44], ⟨48, true, (61041/500000)⟩⟩, ⟨.polynomial 13, [78, 3, 17, 73, 43], ⟨248, true, (55111/500000)⟩⟩, ⟨.polynomial 14, [8, 35, 82, 19, 58], ⟨129, true, (117849/1000000)⟩⟩]
def state26 : List Endpoint := [⟨129, true, (117849/1000000)⟩, ⟨248, true, (55111/500000)⟩, ⟨48, true, (61041/500000)⟩, ⟨14, true, (295601/1000000)⟩, ⟨148, true, (149161/1000000)⟩, ⟨489, true, (110211/1000000)⟩, ⟨358, true, (30611/250000)⟩, ⟨268, true, (93327/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [14, 64, 19, 72, 45], ⟨279, true, (72391/500000)⟩⟩, ⟨.polynomial 63, [21, 65, 0, 6, 51], ⟨479, true, (46673/500000)⟩⟩, ⟨.polynomial 51, [3, 30, 7, 89, 22, 84, 52], ⟨46, true, (55067/500000)⟩⟩, ⟨.polynomial 16, [80, 27, 13, 25, 79, 87, 51], ⟨47, true, (40567/200000)⟩⟩, ⟨.polynomial 18, [78, 91, 20, 85, 22, 82, 67], ⟨126, true, (2034/15625)⟩⟩, ⟨.polynomial 20, [74, 24, 37, 5, 9, 4, 57], ⟨178, true, (113859/1000000)⟩⟩, ⟨.polynomial 52, [7, 46, 11, 87, 26, 33, 56], ⟨346, true, (32369/250000)⟩⟩, ⟨.polynomial 23, [42, 88, 26, 80, 7, 34, 58], ⟨369, true, (129519/1000000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (129519/1000000)⟩, ⟨346, true, (32369/250000)⟩, ⟨178, true, (113859/1000000)⟩, ⟨126, true, (2034/15625)⟩, ⟨47, true, (40567/200000)⟩, ⟨46, true, (55067/500000)⟩, ⟨479, true, (46673/500000)⟩, ⟨279, true, (72391/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [94, 12, 14, 11, 25, 18, 42], ⟨58, true, (2469/8000)⟩⟩, ⟨.polynomial 53, [89, 7, 20, 40, 23, 41, 59], ⟨347, true, (230597/1000000)⟩⟩, ⟨.polynomial 25, [48, 76, 30, 94, 19, 35, 69], ⟨257, true, (25831/200000)⟩⟩, ⟨.polynomial 68, [48, 79, 87, 95, 29, 36, 71], ⟨357, true, (38221/250000)⟩⟩, ⟨.polynomial 69, [13, 78, 17, 1, 31, 37, 64], ⟨578, true, (32481/250000)⟩⟩, ⟨.polynomial 54, [26, 42, 83, 20, 25, 46, 65], ⟨568, true, (46493/200000)⟩⟩, ⟨.polynomial 70, [51, 79, 17, 86, 32, 12, 48], ⟨79, true, (130489/1000000)⟩⟩, ⟨.polynomial 27, [102, 12, 94], ⟨24, true, (148067/500000)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (148067/500000)⟩, ⟨79, true, (130489/1000000)⟩, ⟨568, true, (46493/200000)⟩, ⟨578, true, (32481/250000)⟩, ⟨357, true, (38221/250000)⟩, ⟨257, true, (25831/200000)⟩, ⟨347, true, (230597/1000000)⟩, ⟨58, true, (2469/8000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [103, 98, 23], ⟨28, true, (279327/1000000)⟩⟩, ⟨.polynomial 28, [102, 14, 10], ⟨34, true, (33261/100000)⟩⟩, ⟨.polynomial 30, [14, 3, 16], ⟨49, true, (42667/100000)⟩⟩, ⟨.polynomial 31, [103, 4, 85], ⟨59, true, (316489/1000000)⟩⟩, ⟨.polynomial 33, [101, 28, 12], ⟨239, true, (1469/4000)⟩⟩, ⟨.polynomial 35, [99, 28, 7], ⟨258, true, (52349/125000)⟩⟩, ⟨.polynomial 36, [11, 21, 88], ⟨259, true, (366937/1000000)⟩⟩, ⟨.polynomial 55, [13, 95, 21], ⟨349, true, (416943/1000000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (416943/1000000)⟩, ⟨259, true, (366937/1000000)⟩, ⟨258, true, (52349/125000)⟩, ⟨239, true, (1469/4000)⟩, ⟨59, true, (316489/1000000)⟩, ⟨49, true, (42667/100000)⟩, ⟨34, true, (33261/100000)⟩, ⟨28, true, (279327/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [93, 22, 89], ⟨149, true, (139673/500000)⟩⟩, ⟨.polynomial 71, [93, 12, 19], ⟨158, true, (336783/1000000)⟩⟩, ⟨.polynomial 38, [20, 91, 90], ⟨189, true, (299859/1000000)⟩⟩, ⟨.polynomial 56, [42, 50], ⟨234, true, (30581/250000)⟩⟩, ⟨.polynomial 57, [38], ⟨134, false, (343887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [91, 102, 59, 114, 31, 104, 33], ⟨468, true, (105221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [91, 57, 112, 115, 46, 104, 4], ⟨156, true, (369831/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [89, 99, 55, 115, 33, 102, 35], ⟨478, true, (105221/1000000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (105221/1000000)⟩, ⟨156, true, (369831/1000000)⟩, ⟨468, true, (105221/1000000)⟩, ⟨134, false, (343887/500000)⟩, ⟨234, true, (30581/250000)⟩, ⟨189, true, (299859/1000000)⟩, ⟨158, true, (336783/1000000)⟩, ⟨149, true, (139673/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨478, true, (105221/1000000)⟩, ⟨156, true, (369831/1000000)⟩, ⟨468, true, (105221/1000000)⟩, ⟨134, false, (343887/500000)⟩, ⟨234, true, (30581/250000)⟩, ⟨189, true, (299859/1000000)⟩, ⟨149, true, (139673/500000)⟩, ⟨349, true, (416943/1000000)⟩, ⟨259, true, (366937/1000000)⟩, ⟨258, true, (52349/125000)⟩, ⟨239, true, (1469/4000)⟩, ⟨59, true, (316489/1000000)⟩, ⟨49, true, (42667/100000)⟩, ⟨34, true, (33261/100000)⟩, ⟨28, true, (279327/1000000)⟩, ⟨24, true, (148067/500000)⟩, ⟨79, true, (130489/1000000)⟩, ⟨357, true, (38221/250000)⟩, ⟨257, true, (25831/200000)⟩, ⟨58, true, (2469/8000)⟩, ⟨369, true, (129519/1000000)⟩, ⟨346, true, (32369/250000)⟩, ⟨126, true, (2034/15625)⟩, ⟨479, true, (46673/500000)⟩, ⟨279, true, (72391/500000)⟩, ⟨129, true, (117849/1000000)⟩, ⟨248, true, (55111/500000)⟩, ⟨269, true, (144731/1000000)⟩, ⟨29, true, (58897/500000)⟩, ⟨389, true, (102851/250000)⟩, ⟨245, true, (414121/1000000)⟩, ⟨15, true, (21271/62500)⟩, ⟨13, true, (21271/62500)⟩, ⟨289, true, (707569/1000000)⟩, ⟨249, true, (707569/1000000)⟩, ⟨456, true, (228121/1000000)⟩, ⟨356, true, (76157/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 27, 30, 31, 32, 33, 40, 41, 43, 45, 48, 50, 51, 52, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [51, 60, 16, 78, 15, 30, 34], ⟨247, true, (18943/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 61, 17, 79, 82, 73, 28], ⟨267, true, (100417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [53, 62, 18, 80, 16, 11, 35], ⟨278, true, (368783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 39, 75, 78, 85, 35, 34], ⟨16, true, (155031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 71, 26, 79, 38, 11, 10], ⟨469, true, (368357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 72, 27, 80, 29, 71, 64], ⟨679, true, (12553/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [55, 73, 28, 81, 39, 35, 11], ⟨689, true, (380701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [55, 42, 79, 80, 35, 19, 18], ⟨69, true, (37241/200000)⟩⟩]
def state31 : List Endpoint := [⟨69, true, (37241/200000)⟩, ⟨689, true, (380701/1000000)⟩, ⟨679, true, (12553/125000)⟩, ⟨469, true, (368357/1000000)⟩, ⟨16, true, (155031/1000000)⟩, ⟨278, true, (368783/1000000)⟩, ⟨267, true, (100417/1000000)⟩, ⟨247, true, (18943/50000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [56, 43, 80, 81, 42, 16], ⟨269, true, (18103/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [55, 4, 0, 82, 35, 42], ⟨268, true, (93353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 5, 1, 83, 84, 79, 39], ⟨368, true, (126807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 34, 35, 10, 85, 80, 40], ⟨378, true, (9229/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 5, 3, 2, 42, 77, 76], ⟨456, true, (9303/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 71, 37, 10, 43, 78, 77], ⟨457, true, (15887/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 74, 80, 31, 46, 45, 91], ⟨17, true, (155031/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [54, 73, 81, 3, 19, 41, 61], ⟨247, false, (60843/100000)⟩⟩]
def state32 : List Endpoint := [⟨247, false, (60843/100000)⟩, ⟨17, true, (155031/1000000)⟩, ⟨457, true, (15887/125000)⟩, ⟨456, true, (9303/40000)⟩, ⟨378, true, (9229/40000)⟩, ⟨368, true, (126807/1000000)⟩, ⟨268, true, (93353/1000000)⟩, ⟨269, true, (18103/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 74, 82, 4, 26, 49], ⟨279, true, (72433/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 79, 80, 3, 30, 97, 49], ⟨37, true, (367321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 80, 81, 4, 39, 54, 85], ⟨367, true, (1089/10000)⟩⟩, ⟨.polynomial 59, [48, 56], ⟨138, true, (66893/250000)⟩⟩, ⟨.polynomial 41, [18, 14], ⟨249, true, (707691/1000000)⟩⟩, ⟨.polynomial 42, [19, 15], ⟨289, true, (707691/1000000)⟩⟩, ⟨.polynomial 67, [103, 98, 12], ⟨28, true, (279353/1000000)⟩⟩, ⟨.polynomial 43, [102, 19, 90], ⟨13, true, (341031/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (341031/1000000)⟩, ⟨28, true, (279353/1000000)⟩, ⟨289, true, (707691/1000000)⟩, ⟨249, true, (707691/1000000)⟩, ⟨138, true, (66893/250000)⟩, ⟨367, true, (1089/10000)⟩, ⟨37, true, (367321/1000000)⟩, ⟨279, true, (72433/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [103, 100, 13], ⟨38, true, (312807/1000000)⟩⟩, ⟨.polynomial 45, [103, 10, 87], ⟨15, true, (341031/1000000)⟩⟩, ⟨.polynomial 46, [101, 24, 7], ⟨237, true, (302317/1000000)⟩⟩, ⟨.polynomial 47, [102, 18, 47], ⟨239, true, (367343/1000000)⟩⟩, ⟨.polynomial 0, [101, 100, 15], ⟨245, true, (16743/40000)⟩⟩, ⟨.polynomial 48, [47, 12, 89], ⟨259, true, (367021/1000000)⟩⟩, ⟨.polynomial 49, [18, 96, 88], ⟨389, true, (16669/40000)⟩⟩, ⟨.polynomial 50, [17, 94, 93], ⟨145, true, (39137/125000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (39137/125000)⟩, ⟨389, true, (16669/40000)⟩, ⟨259, true, (367021/1000000)⟩, ⟨245, true, (16743/40000)⟩, ⟨239, true, (367343/1000000)⟩, ⟨237, true, (302317/1000000)⟩, ⟨15, true, (341031/1000000)⟩, ⟨38, true, (312807/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨145, true, (39137/125000)⟩, ⟨389, true, (16669/40000)⟩, ⟨259, true, (367021/1000000)⟩, ⟨245, true, (16743/40000)⟩, ⟨239, true, (367343/1000000)⟩, ⟨237, true, (302317/1000000)⟩, ⟨15, true, (341031/1000000)⟩, ⟨38, true, (312807/1000000)⟩, ⟨13, true, (341031/1000000)⟩, ⟨28, true, (279353/1000000)⟩, ⟨289, true, (707691/1000000)⟩, ⟨249, true, (707691/1000000)⟩, ⟨138, true, (66893/250000)⟩, ⟨37, true, (367321/1000000)⟩, ⟨247, false, (60843/100000)⟩, ⟨17, true, (155031/1000000)⟩, ⟨457, true, (15887/125000)⟩, ⟨456, true, (9303/40000)⟩, ⟨368, true, (126807/1000000)⟩, ⟨69, true, (37241/200000)⟩, ⟨689, true, (380701/1000000)⟩, ⟨16, true, (155031/1000000)⟩, ⟨247, true, (18943/50000)⟩, ⟨478, true, (105221/1000000)⟩, ⟨156, true, (369831/1000000)⟩, ⟨468, true, (105221/1000000)⟩, ⟨134, false, (343887/500000)⟩, ⟨234, true, (30581/250000)⟩, ⟨189, true, (299859/1000000)⟩, ⟨149, true, (139673/500000)⟩, ⟨34, true, (33261/100000)⟩, ⟨24, true, (148067/500000)⟩, ⟨58, true, (2469/8000)⟩, ⟨369, true, (129519/1000000)⟩, ⟨129, true, (117849/1000000)⟩, ⟨248, true, (55111/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 24, 25, 28, 31, 32, 33, 34, 35, 36, 37, 38, 45, 47, 51, 52, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [81, 10, 9, 34, 44], ⟨29, true, (23579/200000)⟩⟩, ⟨.polynomial 3, [73, 3, 12, 72, 48], ⟨269, true, (36213/250000)⟩⟩, ⟨.polynomial 60, [74, 12, 37, 0, 47], ⟨268, true, (9337/100000)⟩⟩, ⟨.polynomial 61, [73, 15, 71, 70, 29], ⟨358, true, (124051/1000000)⟩⟩, ⟨.polynomial 8, [39, 67, 15, 68, 51], ⟨489, true, (689/6250)⟩⟩, ⟨.polynomial 9, [74, 69, 73, 5, 47], ⟨148, true, (74667/500000)⟩⟩, ⟨.polynomial 62, [14, 6, 12, 75, 47], ⟨14, true, (296547/1000000)⟩⟩, ⟨.polynomial 12, [14, 71, 39, 75, 47], ⟨48, true, (12327/100000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (12327/100000)⟩, ⟨14, true, (296547/1000000)⟩, ⟨148, true, (74667/500000)⟩, ⟨489, true, (689/6250)⟩, ⟨358, true, (124051/1000000)⟩, ⟨268, true, (9337/100000)⟩, ⟨269, true, (36213/250000)⟩, ⟨29, true, (23579/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 13, [81, 3, 18, 76, 46], ⟨248, true, (55121/500000)⟩⟩, ⟨.polynomial 14, [8, 38, 85, 20, 61], ⟨129, true, (58957/500000)⟩⟩, ⟨.polynomial 15, [14, 67, 20, 75, 48], ⟨279, true, (28979/200000)⟩⟩, ⟨.polynomial 63, [22, 68, 0, 6, 54], ⟨479, true, (46689/500000)⟩⟩, ⟨.polynomial 51, [3, 31, 7, 92, 23, 87, 55], ⟨46, true, (110283/1000000)⟩⟩, ⟨.polynomial 16, [83, 28, 13, 26, 82, 90, 54], ⟨47, true, (51029/250000)⟩⟩, ⟨.polynomial 72, [81, 86, 38, 41, 80, 17, 60], ⟨356, true, (76453/500000)⟩⟩, ⟨.polynomial 18, [82, 95, 21, 89, 23, 86, 71], ⟨126, true, (65163/500000)⟩⟩]
def state36 : List Endpoint := [⟨126, true, (65163/500000)⟩, ⟨356, true, (76453/500000)⟩, ⟨47, true, (51029/250000)⟩, ⟨46, true, (110283/1000000)⟩, ⟨479, true, (46689/500000)⟩, ⟨279, true, (28979/200000)⟩, ⟨129, true, (58957/500000)⟩, ⟨248, true, (55121/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [78, 26, 39, 6, 10, 5, 61], ⟨178, true, (114011/1000000)⟩⟩, ⟨.polynomial 52, [8, 50, 12, 91, 28, 35, 60], ⟨346, true, (4077/31250)⟩⟩, ⟨.polynomial 23, [46, 92, 28, 84, 8, 36, 62], ⟨369, true, (129737/1000000)⟩⟩, ⟨.polynomial 64, [98, 13, 15, 12, 26, 19, 45], ⟨58, true, (19451/62500)⟩⟩, ⟨.polynomial 53, [93, 8, 21, 42, 24, 43, 63], ⟨347, true, (117149/500000)⟩⟩, ⟨.polynomial 25, [52, 80, 32, 98, 20, 37, 73], ⟨257, true, (129367/1000000)⟩⟩, ⟨.polynomial 68, [52, 83, 91, 99, 30, 38, 75], ⟨357, true, (76861/500000)⟩⟩, ⟨.polynomial 69, [14, 82, 18, 1, 33, 39, 68], ⟨578, true, (65339/500000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (65339/500000)⟩, ⟨357, true, (76861/500000)⟩, ⟨257, true, (129367/1000000)⟩, ⟨347, true, (117149/500000)⟩, ⟨58, true, (19451/62500)⟩, ⟨369, true, (129737/1000000)⟩, ⟨346, true, (4077/31250)⟩, ⟨178, true, (114011/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [27, 44, 87, 21, 26, 49, 69], ⟨568, true, (117969/500000)⟩⟩, ⟨.polynomial 70, [55, 83, 18, 90, 33, 13, 51], ⟨79, true, (1051/8000)⟩⟩, ⟨.polynomial 27, [106, 13, 98], ⟨24, true, (296283/1000000)⟩⟩, ⟨.polynomial 65, [107, 102, 24], ⟨28, true, (27937/100000)⟩⟩, ⟨.polynomial 28, [106, 15, 10], ⟨34, true, (333747/1000000)⟩⟩, ⟨.polynomial 30, [15, 3, 17], ⟨49, true, (428869/1000000)⟩⟩, ⟨.polynomial 31, [107, 4, 89], ⟨59, true, (2539/8000)⟩⟩, ⟨.polynomial 33, [105, 29, 12], ⟨239, true, (367589/1000000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (367589/1000000)⟩, ⟨59, true, (2539/8000)⟩, ⟨49, true, (428869/1000000)⟩, ⟨34, true, (333747/1000000)⟩, ⟨28, true, (27937/100000)⟩, ⟨24, true, (296283/1000000)⟩, ⟨79, true, (1051/8000)⟩, ⟨568, true, (117969/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 35, [103, 29, 7], ⟨258, true, (105577/250000)⟩⟩, ⟨.polynomial 36, [11, 22, 92], ⟨259, true, (183631/500000)⟩⟩, ⟨.polynomial 55, [13, 99, 22], ⟨349, true, (105169/250000)⟩⟩, ⟨.polynomial 66, [97, 23, 93], ⟨149, true, (139689/500000)⟩⟩, ⟨.polynomial 71, [97, 12, 19], ⟨158, true, (337689/1000000)⟩⟩, ⟨.polynomial 38, [20, 95, 94], ⟨189, true, (300011/1000000)⟩⟩, ⟨.polynomial 56, [43, 52], ⟨234, true, (122513/1000000)⟩⟩, ⟨.polynomial 57, [39], ⟨134, false, (85863/125000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (85863/125000)⟩, ⟨234, true, (122513/1000000)⟩, ⟨189, true, (300011/1000000)⟩, ⟨158, true, (337689/1000000)⟩, ⟨149, true, (139689/500000)⟩, ⟨349, true, (105169/250000)⟩, ⟨259, true, (183631/500000)⟩, ⟨258, true, (105577/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨134, false, (85863/125000)⟩, ⟨234, true, (122513/1000000)⟩, ⟨189, true, (300011/1000000)⟩, ⟨158, true, (337689/1000000)⟩, ⟨149, true, (139689/500000)⟩, ⟨349, true, (105169/250000)⟩, ⟨259, true, (183631/500000)⟩, ⟨258, true, (105577/250000)⟩, ⟨239, true, (367589/1000000)⟩, ⟨59, true, (2539/8000)⟩, ⟨49, true, (428869/1000000)⟩, ⟨34, true, (333747/1000000)⟩, ⟨28, true, (27937/100000)⟩, ⟨24, true, (296283/1000000)⟩, ⟨79, true, (1051/8000)⟩, ⟨357, true, (76861/500000)⟩, ⟨257, true, (129367/1000000)⟩, ⟨58, true, (19451/62500)⟩, ⟨369, true, (129737/1000000)⟩, ⟨346, true, (4077/31250)⟩, ⟨126, true, (65163/500000)⟩, ⟨356, true, (76453/500000)⟩, ⟨479, true, (46689/500000)⟩, ⟨279, true, (28979/200000)⟩, ⟨129, true, (58957/500000)⟩, ⟨248, true, (55121/500000)⟩, ⟨48, true, (12327/100000)⟩, ⟨148, true, (74667/500000)⟩, ⟨269, true, (36213/250000)⟩, ⟨29, true, (23579/200000)⟩, ⟨389, true, (16669/40000)⟩, ⟨245, true, (16743/40000)⟩, ⟨15, true, (341031/1000000)⟩, ⟨13, true, (341031/1000000)⟩, ⟨289, true, (707691/1000000)⟩, ⟨249, true, (707691/1000000)⟩, ⟨17, true, (155031/1000000)⟩, ⟨456, true, (9303/40000)⟩, ⟨368, true, (126807/1000000)⟩, ⟨16, true, (155031/1000000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 24, 25, 28, 29, 30, 31, 32, 34, 38, 39, 41, 43, 46, 48, 50, 51, 55, 57, 58, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 70, 39, 82, 26, 72, 27], ⟨468, true, (105417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 39, 80, 83, 33, 72, 4], ⟨156, true, (185273/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 67, 38, 83, 28, 70, 29], ⟨478, true, (105417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 66, 17, 84, 16, 34, 38], ⟨247, true, (190019/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 67, 18, 85, 88, 79, 32], ⟨267, true, (50217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [59, 68, 19, 86, 17, 12, 39], ⟨278, true, (92433/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 27, 81, 84, 91, 39, 38], ⟨16, true, (31041/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 77, 27, 85, 42, 12, 11], ⟨469, true, (184589/500000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (184589/500000)⟩, ⟨16, true, (31041/200000)⟩, ⟨278, true, (92433/250000)⟩, ⟨267, true, (50217/500000)⟩, ⟨247, true, (190019/500000)⟩, ⟨478, true, (105417/1000000)⟩, ⟨156, true, (185273/500000)⟩, ⟨468, true, (105417/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 78, 28, 86, 31, 77, 70], ⟨679, true, (2511/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 79, 29, 87, 43, 39, 11], ⟨689, true, (381913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 47, 85, 86, 39, 20, 19], ⟨69, true, (37339/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 48, 86, 87, 46, 17], ⟨269, true, (36221/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [61, 4, 0, 88, 37, 46], ⟨268, true, (93377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [62, 5, 1, 89, 90, 85, 43], ⟨368, true, (31843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 36, 37, 10, 91, 86, 44], ⟨378, true, (116731/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 5, 3, 2, 46, 83, 82], ⟨456, true, (234961/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (234961/1000000)⟩, ⟨378, true, (116731/500000)⟩, ⟨368, true, (31843/250000)⟩, ⟨268, true, (93377/1000000)⟩, ⟨269, true, (36221/250000)⟩, ⟨69, true, (37339/200000)⟩, ⟨689, true, (381913/1000000)⟩, ⟨679, true, (2511/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 77, 39, 10, 47, 84, 83], ⟨457, true, (127569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 80, 86, 32, 50, 49, 97], ⟨17, true, (31041/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [60, 79, 87, 3, 19, 43, 67], ⟨247, false, (304201/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [61, 80, 88, 4, 27, 53], ⟨279, true, (144929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 85, 86, 3, 31, 103, 53], ⟨37, true, (14727/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 86, 87, 4, 40, 42, 91], ⟨367, true, (54581/500000)⟩⟩, ⟨.polynomial 59, [52, 62], ⟨138, true, (271033/1000000)⟩⟩, ⟨.polynomial 41, [18, 14], ⟨249, true, (176931/250000)⟩⟩]
def state42 : List Endpoint := [⟨249, true, (176931/250000)⟩, ⟨138, true, (271033/1000000)⟩, ⟨367, true, (54581/500000)⟩, ⟨37, true, (14727/40000)⟩, ⟨279, true, (144929/1000000)⟩, ⟨247, false, (304201/500000)⟩, ⟨17, true, (31041/200000)⟩, ⟨457, true, (127569/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 42, [19, 15], ⟨289, true, (176931/250000)⟩⟩, ⟨.polynomial 67, [109, 104, 12], ⟨28, true, (279377/1000000)⟩⟩, ⟨.polynomial 43, [108, 19, 96], ⟨13, true, (68241/200000)⟩⟩, ⟨.polynomial 44, [109, 106, 13], ⟨38, true, (78343/250000)⟩⟩, ⟨.polynomial 45, [109, 10, 93], ⟨15, true, (68241/200000)⟩⟩, ⟨.polynomial 46, [107, 24, 7], ⟨237, true, (75649/250000)⟩⟩, ⟨.polynomial 47, [108, 18, 48], ⟨239, true, (367621/1000000)⟩⟩, ⟨.polynomial 0, [107, 106, 15], ⟨245, true, (420961/1000000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (420961/1000000)⟩, ⟨239, true, (367621/1000000)⟩, ⟨237, true, (75649/250000)⟩, ⟨15, true, (68241/200000)⟩, ⟨38, true, (78343/250000)⟩, ⟨13, true, (68241/200000)⟩, ⟨28, true, (279377/1000000)⟩, ⟨289, true, (176931/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨245, true, (420961/1000000)⟩, ⟨239, true, (367621/1000000)⟩, ⟨237, true, (75649/250000)⟩, ⟨15, true, (68241/200000)⟩, ⟨38, true, (78343/250000)⟩, ⟨13, true, (68241/200000)⟩, ⟨28, true, (279377/1000000)⟩, ⟨289, true, (176931/250000)⟩, ⟨249, true, (176931/250000)⟩, ⟨138, true, (271033/1000000)⟩, ⟨37, true, (14727/40000)⟩, ⟨279, true, (144929/1000000)⟩, ⟨247, false, (304201/500000)⟩, ⟨17, true, (31041/200000)⟩, ⟨457, true, (127569/1000000)⟩, ⟨456, true, (234961/1000000)⟩, ⟨378, true, (116731/500000)⟩, ⟨368, true, (31843/250000)⟩, ⟨69, true, (37339/200000)⟩, ⟨689, true, (381913/1000000)⟩, ⟨16, true, (31041/200000)⟩, ⟨247, true, (190019/500000)⟩, ⟨478, true, (105417/1000000)⟩, ⟨156, true, (185273/500000)⟩, ⟨468, true, (105417/1000000)⟩, ⟨134, false, (85863/125000)⟩, ⟨234, true, (122513/1000000)⟩, ⟨189, true, (300011/1000000)⟩, ⟨149, true, (139689/500000)⟩, ⟨34, true, (333747/1000000)⟩, ⟨24, true, (296283/1000000)⟩, ⟨257, true, (129367/1000000)⟩, ⟨58, true, (19451/62500)⟩, ⟨369, true, (129737/1000000)⟩, ⟨129, true, (58957/500000)⟩, ⟨248, true, (55121/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 28, 29, 30, 31, 32, 33, 34, 36, 43, 45, 48, 49, 50, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [31, 11, 59], ⟨259, true, (5739/15625)⟩⟩, ⟨.polynomial 49, [17, 66, 58], ⟨389, true, (209731/500000)⟩⟩, ⟨.polynomial 50, [16, 64, 63], ⟨145, true, (313569/1000000)⟩⟩, ⟨.polynomial 2, [84, 10, 9, 37, 47], ⟨29, true, (29481/250000)⟩⟩, ⟨.polynomial 3, [76, 3, 12, 75, 51], ⟨269, true, (72447/500000)⟩⟩, ⟨.polynomial 60, [77, 12, 40, 0, 50], ⟨268, true, (46691/500000)⟩⟩, ⟨.polynomial 61, [76, 15, 74, 73, 31], ⟨358, true, (31221/250000)⟩⟩, ⟨.polynomial 8, [42, 70, 15, 71, 54], ⟨489, true, (110247/1000000)⟩⟩]
def state44 : List Endpoint := [⟨489, true, (110247/1000000)⟩, ⟨358, true, (31221/250000)⟩, ⟨268, true, (46691/500000)⟩, ⟨269, true, (72447/500000)⟩, ⟨29, true, (29481/250000)⟩, ⟨145, true, (313569/1000000)⟩, ⟨389, true, (209731/500000)⟩, ⟨259, true, (5739/15625)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 9, [77, 72, 76, 5, 50], ⟨148, true, (37357/250000)⟩⟩, ⟨.polynomial 62, [14, 6, 12, 78, 50], ⟨14, true, (59377/200000)⟩⟩, ⟨.polynomial 12, [14, 74, 42, 78, 50], ⟨48, true, (15487/125000)⟩⟩, ⟨.polynomial 13, [84, 3, 18, 79, 49], ⟨248, true, (13781/125000)⟩⟩, ⟨.polynomial 14, [8, 40, 88, 20, 64], ⟨129, true, (29483/250000)⟩⟩, ⟨.polynomial 15, [14, 70, 20, 78, 51], ⟨279, true, (144937/1000000)⟩⟩, ⟨.polynomial 63, [22, 71, 0, 6, 57], ⟨479, true, (23347/250000)⟩⟩, ⟨.polynomial 51, [3, 33, 7, 95, 23, 90, 58], ⟨46, true, (2207/20000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (2207/20000)⟩, ⟨479, true, (23347/250000)⟩, ⟨279, true, (144937/1000000)⟩, ⟨129, true, (29483/250000)⟩, ⟨248, true, (13781/125000)⟩, ⟨48, true, (15487/125000)⟩, ⟨14, true, (59377/200000)⟩, ⟨148, true, (37357/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 16, [86, 29, 13, 26, 85, 93, 57], ⟨47, true, (204653/1000000)⟩⟩, ⟨.polynomial 72, [84, 89, 40, 43, 83, 17, 63], ⟨356, true, (7667/50000)⟩⟩, ⟨.polynomial 18, [85, 98, 21, 92, 23, 89, 74], ⟨126, true, (130363/1000000)⟩⟩, ⟨.polynomial 20, [81, 26, 41, 6, 10, 5, 64], ⟨178, true, (57033/500000)⟩⟩, ⟨.polynomial 52, [8, 53, 12, 94, 28, 37, 63], ⟨346, true, (65477/500000)⟩⟩, ⟨.polynomial 23, [48, 95, 28, 87, 8, 38, 65], ⟨369, true, (1623/12500)⟩⟩, ⟨.polynomial 64, [101, 13, 15, 12, 26, 19, 47], ⟨58, true, (156289/500000)⟩⟩, ⟨.polynomial 53, [96, 8, 21, 44, 24, 45, 66], ⟨347, true, (118081/500000)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (118081/500000)⟩, ⟨58, true, (156289/500000)⟩, ⟨369, true, (1623/12500)⟩, ⟨346, true, (65477/500000)⟩, ⟨178, true, (57033/500000)⟩, ⟨126, true, (130363/1000000)⟩, ⟨356, true, (7667/50000)⟩, ⟨47, true, (204653/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 25, [54, 83, 32, 101, 20, 38, 76], ⟨257, true, (64729/500000)⟩⟩, ⟨.polynomial 68, [54, 86, 94, 102, 30, 39, 78], ⟨357, true, (38527/250000)⟩⟩, ⟨.polynomial 69, [14, 85, 18, 1, 33, 40, 71], ⟨578, true, (65539/500000)⟩⟩, ⟨.polynomial 54, [27, 46, 90, 21, 26, 51, 72], ⟨568, true, (118837/500000)⟩⟩, ⟨.polynomial 70, [57, 86, 18, 93, 33, 13, 53], ⟨79, true, (131769/1000000)⟩⟩, ⟨.polynomial 27, [109, 13, 101], ⟨24, true, (5927/20000)⟩⟩, ⟨.polynomial 65, [110, 105, 24], ⟨28, true, (139691/500000)⟩⟩, ⟨.polynomial 28, [109, 15, 10], ⟨34, true, (10447/31250)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (10447/31250)⟩, ⟨28, true, (139691/500000)⟩, ⟨24, true, (5927/20000)⟩, ⟨79, true, (131769/1000000)⟩, ⟨568, true, (118837/500000)⟩, ⟨578, true, (65539/500000)⟩, ⟨357, true, (38527/250000)⟩, ⟨257, true, (64729/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 30, [15, 3, 17], ⟨49, true, (42981/100000)⟩⟩, ⟨.polynomial 31, [110, 4, 92], ⟨59, true, (317769/1000000)⟩⟩, ⟨.polynomial 33, [108, 29, 12], ⟨239, true, (183867/500000)⟩⟩, ⟨.polynomial 35, [106, 29, 7], ⟨258, true, (53007/125000)⟩⟩, ⟨.polynomial 36, [11, 22, 95], ⟨259, true, (73479/200000)⟩⟩, ⟨.polynomial 55, [13, 102, 22], ⟨349, true, (8451/20000)⟩⟩, ⟨.polynomial 66, [100, 23, 96], ⟨149, true, (69847/250000)⟩⟩, ⟨.polynomial 71, [100, 12, 19], ⟨158, true, (10567/31250)⟩⟩]
def state48 : List Endpoint := [⟨158, true, (10567/31250)⟩, ⟨149, true, (69847/250000)⟩, ⟨349, true, (8451/20000)⟩, ⟨259, true, (73479/200000)⟩, ⟨258, true, (53007/125000)⟩, ⟨239, true, (183867/500000)⟩, ⟨59, true, (317769/1000000)⟩, ⟨49, true, (42981/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨158, true, (10567/31250)⟩, ⟨149, true, (69847/250000)⟩, ⟨349, true, (8451/20000)⟩, ⟨259, true, (73479/200000)⟩, ⟨258, true, (53007/125000)⟩, ⟨239, true, (183867/500000)⟩, ⟨59, true, (317769/1000000)⟩, ⟨49, true, (42981/100000)⟩, ⟨34, true, (10447/31250)⟩, ⟨28, true, (139691/500000)⟩, ⟨24, true, (5927/20000)⟩, ⟨79, true, (131769/1000000)⟩, ⟨357, true, (38527/250000)⟩, ⟨257, true, (64729/500000)⟩, ⟨58, true, (156289/500000)⟩, ⟨369, true, (1623/12500)⟩, ⟨346, true, (65477/500000)⟩, ⟨178, true, (57033/500000)⟩, ⟨126, true, (130363/1000000)⟩, ⟨356, true, (7667/50000)⟩, ⟨479, true, (23347/250000)⟩, ⟨279, true, (144937/1000000)⟩, ⟨129, true, (29483/250000)⟩, ⟨248, true, (13781/125000)⟩, ⟨48, true, (15487/125000)⟩, ⟨148, true, (37357/250000)⟩, ⟨269, true, (72447/500000)⟩, ⟨29, true, (29481/250000)⟩, ⟨145, true, (313569/1000000)⟩, ⟨389, true, (209731/500000)⟩, ⟨245, true, (420961/1000000)⟩, ⟨237, true, (75649/250000)⟩, ⟨15, true, (68241/200000)⟩, ⟨13, true, (68241/200000)⟩, ⟨289, true, (176931/250000)⟩, ⟨249, true, (176931/250000)⟩, ⟨247, false, (304201/500000)⟩, ⟨17, true, (31041/200000)⟩, ⟨456, true, (234961/1000000)⟩, ⟨368, true, (31843/250000)⟩, ⟨16, true, (31041/200000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 35, 36, 37, 38, 40, 42, 43, 45, 47, 48, 52, 53, 55, 57, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 38, [17, 63, 62], ⟨189, true, (150033/500000)⟩⟩, ⟨.polynomial 56, [32, 37], ⟨234, true, (24527/200000)⟩⟩, ⟨.polynomial 57, [30], ⟨134, false, (686431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 74, 43, 86, 27, 76, 28], ⟨468, true, (1319/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [63, 43, 84, 87, 36, 76, 4], ⟨156, true, (74173/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 71, 42, 87, 29, 74, 30], ⟨478, true, (1319/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [61, 70, 17, 88, 16, 36, 41], ⟨247, true, (190323/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [62, 71, 18, 89, 92, 83, 33], ⟨267, true, (2511/25000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (2511/25000)⟩, ⟨247, true, (190323/500000)⟩, ⟨478, true, (1319/12500)⟩, ⟨156, true, (74173/200000)⟩, ⟨468, true, (1319/12500)⟩, ⟨134, false, (686431/1000000)⟩, ⟨234, true, (24527/200000)⟩, ⟨189, true, (150033/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [63, 72, 19, 90, 17, 12, 42], ⟨278, true, (185093/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [63, 28, 85, 88, 95, 42, 41], ⟨16, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 81, 28, 89, 45, 12, 11], ⟨469, true, (184787/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 82, 29, 90, 32, 81, 74], ⟨679, true, (50223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 83, 30, 91, 46, 41, 11], ⟨689, true, (382511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [65, 51, 89, 90, 40, 20, 19], ⟨69, true, (11681/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 52, 90, 91, 49, 17], ⟨269, true, (144907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [65, 4, 0, 92, 38, 49], ⟨268, true, (18677/200000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (18677/200000)⟩, ⟨269, true, (144907/1000000)⟩, ⟨69, true, (11681/62500)⟩, ⟨689, true, (382511/1000000)⟩, ⟨679, true, (50223/500000)⟩, ⟨469, true, (184787/500000)⟩, ⟨16, true, (155249/1000000)⟩, ⟨278, true, (185093/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 5, 1, 93, 94, 89, 45], ⟨368, true, (127663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 37, 38, 10, 95, 90, 46], ⟨378, true, (58719/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 5, 3, 2, 48, 87, 86], ⟨456, true, (118113/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 81, 40, 10, 49, 88, 87], ⟨457, true, (63911/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 84, 90, 32, 53, 52, 101], ⟨17, true, (155249/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [64, 83, 91, 3, 19, 44, 71], ⟨247, false, (9506/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 84, 92, 4, 27, 56], ⟨279, true, (144953/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 89, 90, 3, 31, 107, 56], ⟨37, true, (92139/250000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (92139/250000)⟩, ⟨279, true, (144953/1000000)⟩, ⟨247, false, (9506/15625)⟩, ⟨17, true, (155249/1000000)⟩, ⟨457, true, (63911/500000)⟩, ⟨456, true, (118113/500000)⟩, ⟨378, true, (58719/250000)⟩, ⟨368, true, (127663/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨37, true, (92139/250000)⟩, ⟨279, true, (144953/1000000)⟩, ⟨247, false, (9506/15625)⟩, ⟨17, true, (155249/1000000)⟩, ⟨457, true, (63911/500000)⟩, ⟨456, true, (118113/500000)⟩, ⟨378, true, (58719/250000)⟩, ⟨368, true, (127663/1000000)⟩, ⟨268, true, (18677/200000)⟩, ⟨269, true, (144907/1000000)⟩, ⟨69, true, (11681/62500)⟩, ⟨689, true, (382511/1000000)⟩, ⟨679, true, (50223/500000)⟩, ⟨16, true, (155249/1000000)⟩, ⟨267, true, (2511/25000)⟩, ⟨247, true, (190323/500000)⟩, ⟨478, true, (1319/12500)⟩, ⟨156, true, (74173/200000)⟩, ⟨468, true, (1319/12500)⟩, ⟨134, false, (686431/1000000)⟩, ⟨234, true, (24527/200000)⟩, ⟨189, true, (150033/500000)⟩, ⟨149, true, (69847/250000)⟩, ⟨34, true, (10447/31250)⟩, ⟨24, true, (5927/20000)⟩, ⟨257, true, (64729/500000)⟩, ⟨58, true, (156289/500000)⟩, ⟨369, true, (1623/12500)⟩, ⟨346, true, (65477/500000)⟩, ⟨356, true, (7667/50000)⟩, ⟨129, true, (29483/250000)⟩, ⟨248, true, (13781/125000)⟩, ⟨389, true, (209731/500000)⟩, ⟨189, false, (808299121/1250000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 32, 34, 37, 38, 39, 40, 43, 46, 47, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 58, 59, 4, 28, 29, 63], ⟨367, true, (21863/200000)⟩⟩, ⟨.polynomial 59, [33, 34], ⟨138, true, (272813/1000000)⟩⟩, ⟨.polynomial 41, [16, 14], ⟨249, true, (88467/125000)⟩⟩, ⟨.polynomial 42, [17, 15], ⟨289, true, (88467/125000)⟩⟩, ⟨.polynomial 67, [81, 76, 12], ⟨28, true, (55877/200000)⟩⟩, ⟨.polynomial 43, [80, 18, 68], ⟨13, true, (341249/1000000)⟩⟩, ⟨.polynomial 44, [81, 78, 13], ⟨38, true, (313663/1000000)⟩⟩, ⟨.polynomial 45, [81, 10, 65], ⟨15, true, (341249/1000000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (341249/1000000)⟩, ⟨38, true, (313663/1000000)⟩, ⟨13, true, (341249/1000000)⟩, ⟨28, true, (55877/200000)⟩, ⟨289, true, (88467/125000)⟩, ⟨249, true, (88467/125000)⟩, ⟨138, true, (272813/1000000)⟩, ⟨367, true, (21863/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [79, 22, 7], ⟨237, true, (60551/200000)⟩⟩, ⟨.polynomial 47, [80, 18, 36], ⟨239, true, (367747/1000000)⟩⟩, ⟨.polynomial 0, [79, 78, 15], ⟨245, true, (211113/500000)⟩⟩, ⟨.polynomial 48, [36, 12, 67], ⟨259, true, (367411/1000000)⟩⟩, ⟨.polynomial 49, [18, 74, 66], ⟨389, true, (105219/250000)⟩⟩, ⟨.polynomial 50, [17, 72, 71], ⟨145, true, (156911/500000)⟩⟩, ⟨.polynomial 2, [92, 10, 9, 44, 55], ⟨29, true, (29483/250000)⟩⟩, ⟨.polynomial 3, [84, 3, 12, 83, 59], ⟨269, true, (144911/1000000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (144911/1000000)⟩, ⟨29, true, (29483/250000)⟩, ⟨145, true, (156911/500000)⟩, ⟨389, true, (105219/250000)⟩, ⟨259, true, (367411/1000000)⟩, ⟨245, true, (211113/500000)⟩, ⟨239, true, (367747/1000000)⟩, ⟨237, true, (60551/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 60, [85, 12, 47, 0, 58], ⟨268, true, (46693/500000)⟩⟩, ⟨.polynomial 61, [84, 15, 82, 81, 36], ⟨358, true, (125319/1000000)⟩⟩, ⟨.polynomial 8, [49, 78, 15, 79, 62], ⟨489, true, (441/4000)⟩⟩, ⟨.polynomial 9, [85, 80, 84, 5, 58], ⟨148, true, (74739/500000)⟩⟩, ⟨.polynomial 62, [14, 6, 12, 86, 58], ⟨14, true, (297023/1000000)⟩⟩, ⟨.polynomial 12, [14, 82, 47, 86, 58], ⟨48, true, (1941/15625)⟩⟩, ⟨.polynomial 13, [92, 3, 18, 87, 57], ⟨248, true, (441/4000)⟩⟩, ⟨.polynomial 14, [8, 45, 96, 20, 72], ⟨129, true, (58969/500000)⟩⟩]
def state54 : List Endpoint := [⟨129, true, (58969/500000)⟩, ⟨248, true, (441/4000)⟩, ⟨48, true, (1941/15625)⟩, ⟨14, true, (297023/1000000)⟩, ⟨148, true, (74739/500000)⟩, ⟨489, true, (441/4000)⟩, ⟨358, true, (125319/1000000)⟩, ⟨268, true, (46693/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 15, [14, 78, 20, 86, 59], ⟨279, true, (36239/250000)⟩⟩, ⟨.polynomial 63, [22, 79, 0, 6, 65], ⟨479, true, (5837/62500)⟩⟩, ⟨.polynomial 51, [3, 36, 7, 103, 23, 98, 66], ⟨46, true, (55189/500000)⟩⟩, ⟨.polynomial 16, [94, 30, 13, 27, 93, 101, 65], ⟨47, true, (40981/200000)⟩⟩, ⟨.polynomial 72, [92, 97, 45, 48, 91, 17, 71], ⟨356, true, (153571/1000000)⟩⟩, ⟨.polynomial 18, [93, 106, 21, 100, 23, 97, 82], ⟨126, true, (130373/1000000)⟩⟩, ⟨.polynomial 20, [89, 26, 46, 6, 10, 5, 72], ⟨178, true, (114093/1000000)⟩⟩, ⟨.polynomial 52, [8, 58, 12, 102, 28, 38, 71], ⟨346, true, (26241/200000)⟩⟩]
def state55 : List Endpoint := [⟨346, true, (26241/200000)⟩, ⟨178, true, (114093/1000000)⟩, ⟨126, true, (130373/1000000)⟩, ⟨356, true, (153571/1000000)⟩, ⟨47, true, (40981/200000)⟩, ⟨46, true, (55189/500000)⟩, ⟨479, true, (5837/62500)⟩, ⟨279, true, (36239/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 23, [53, 103, 28, 95, 8, 39, 73], ⟨369, true, (129889/1000000)⟩⟩, ⟨.polynomial 64, [109, 13, 15, 12, 26, 19, 52], ⟨58, true, (156647/500000)⟩⟩, ⟨.polynomial 53, [104, 8, 21, 49, 24, 50, 74], ⟨347, true, (237127/1000000)⟩⟩, ⟨.polynomial 25, [59, 91, 32, 109, 20, 39, 84], ⟨257, true, (4047/31250)⟩⟩, ⟨.polynomial 68, [59, 94, 102, 110, 30, 40, 86], ⟨357, true, (1543/10000)⟩⟩, ⟨.polynomial 69, [14, 93, 18, 1, 33, 41, 79], ⟨578, true, (131291/1000000)⟩⟩, ⟨.polynomial 54, [27, 49, 98, 21, 26, 56, 80], ⟨568, true, (238571/1000000)⟩⟩, ⟨.polynomial 70, [62, 94, 18, 101, 33, 13, 58], ⟨79, true, (65981/500000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (65981/500000)⟩, ⟨568, true, (238571/1000000)⟩, ⟨578, true, (131291/1000000)⟩, ⟨357, true, (1543/10000)⟩, ⟨257, true, (4047/31250)⟩, ⟨347, true, (237127/1000000)⟩, ⟨58, true, (156647/500000)⟩, ⟨369, true, (129889/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨79, true, (65981/500000)⟩, ⟨568, true, (238571/1000000)⟩, ⟨578, true, (131291/1000000)⟩, ⟨357, true, (1543/10000)⟩, ⟨257, true, (4047/31250)⟩, ⟨347, true, (237127/1000000)⟩, ⟨58, true, (156647/500000)⟩, ⟨369, true, (129889/1000000)⟩, ⟨346, true, (26241/200000)⟩, ⟨178, true, (114093/1000000)⟩, ⟨126, true, (130373/1000000)⟩, ⟨356, true, (153571/1000000)⟩, ⟨47, true, (40981/200000)⟩, ⟨46, true, (55189/500000)⟩, ⟨479, true, (5837/62500)⟩, ⟨279, true, (36239/250000)⟩, ⟨129, true, (58969/500000)⟩, ⟨248, true, (441/4000)⟩, ⟨48, true, (1941/15625)⟩, ⟨148, true, (74739/500000)⟩, ⟨489, true, (441/4000)⟩, ⟨268, true, (46693/500000)⟩, ⟨269, true, (144911/1000000)⟩, ⟨29, true, (29483/250000)⟩, ⟨145, true, (156911/500000)⟩, ⟨389, true, (105219/250000)⟩, ⟨245, true, (211113/500000)⟩, ⟨237, true, (60551/200000)⟩, ⟨15, true, (341249/1000000)⟩, ⟨13, true, (341249/1000000)⟩, ⟨289, true, (88467/125000)⟩, ⟨249, true, (88467/125000)⟩, ⟨247, false, (9506/15625)⟩, ⟨17, true, (155249/1000000)⟩, ⟨456, true, (118113/500000)⟩, ⟨368, true, (127663/1000000)⟩, ⟨16, true, (155249/1000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 31, 32, 34, 36, 37, 42, 43, 45, 47, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 27, [80, 13, 72], ⟨24, true, (148189/500000)⟩⟩, ⟨.polynomial 65, [81, 76, 22], ⟨28, true, (139693/500000)⟩⟩, ⟨.polynomial 28, [80, 15, 10], ⟨34, true, (334583/1000000)⟩⟩, ⟨.polynomial 30, [15, 3, 17], ⟨49, true, (430259/1000000)⟩⟩, ⟨.polynomial 31, [81, 4, 63], ⟨59, true, (158981/500000)⟩⟩, ⟨.polynomial 33, [79, 27, 12], ⟨239, true, (1839/5000)⟩⟩, ⟨.polynomial 35, [77, 27, 7], ⟨258, true, (424957/1000000)⟩⟩, ⟨.polynomial 36, [11, 22, 66], ⟨259, true, (18373/50000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (18373/50000)⟩, ⟨258, true, (424957/1000000)⟩, ⟨239, true, (1839/5000)⟩, ⟨59, true, (158981/500000)⟩, ⟨49, true, (430259/1000000)⟩, ⟨34, true, (334583/1000000)⟩, ⟨28, true, (139693/500000)⟩, ⟨24, true, (148189/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 55, [13, 73, 22], ⟨349, true, (423519/1000000)⟩⟩, ⟨.polynomial 66, [71, 23, 67], ⟨149, true, (8731/31250)⟩⟩, ⟨.polynomial 71, [71, 12, 19], ⟨158, true, (21149/62500)⟩⟩, ⟨.polynomial 38, [20, 69, 68], ⟨189, true, (300093/1000000)⟩⟩, ⟨.polynomial 56, [39, 44], ⟨234, true, (7669/62500)⟩⟩, ⟨.polynomial 57, [37], ⟨134, false, (343089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 80, 50, 92, 32, 82, 33], ⟨468, true, (52787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 50, 90, 93, 43, 82, 4], ⟨156, true, (185511/500000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (185511/500000)⟩, ⟨468, true, (52787/500000)⟩, ⟨134, false, (343089/500000)⟩, ⟨234, true, (7669/62500)⟩, ⟨189, true, (300093/1000000)⟩, ⟨158, true, (21149/62500)⟩, ⟨149, true, (8731/31250)⟩, ⟨349, true, (423519/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 77, 49, 93, 34, 80, 35], ⟨478, true, (52787/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 76, 17, 94, 16, 43, 48], ⟨247, true, (2381/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 77, 18, 95, 98, 89, 40], ⟨267, true, (50221/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [69, 78, 19, 96, 17, 12, 49], ⟨278, true, (370417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 31, 91, 94, 101, 49, 48], ⟨16, true, (7763/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 87, 31, 95, 52, 12, 11], ⟨469, true, (14791/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 88, 32, 96, 37, 87, 80], ⟨679, true, (100449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 89, 33, 97, 53, 48, 11], ⟨689, true, (11963/31250)⟩⟩]
def state59 : List Endpoint := [⟨689, true, (11963/31250)⟩, ⟨679, true, (100449/1000000)⟩, ⟨469, true, (14791/40000)⟩, ⟨16, true, (7763/50000)⟩, ⟨278, true, (370417/1000000)⟩, ⟨267, true, (50221/500000)⟩, ⟨247, true, (2381/6250)⟩, ⟨478, true, (52787/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [71, 58, 95, 96, 47, 20, 19], ⟨69, true, (46747/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 59, 96, 97, 56, 17], ⟨269, true, (144917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [71, 4, 0, 98, 43, 56], ⟨268, true, (93387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 5, 1, 99, 100, 95, 52], ⟨368, true, (127813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 42, 43, 10, 101, 96, 53], ⟨378, true, (29451/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 5, 3, 2, 55, 93, 92], ⟨456, true, (236893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 87, 45, 10, 56, 94, 93], ⟨457, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 90, 96, 34, 60, 59, 107], ⟨17, true, (7763/50000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (7763/50000)⟩, ⟨457, true, (31989/250000)⟩, ⟨456, true, (236893/1000000)⟩, ⟨378, true, (29451/125000)⟩, ⟨368, true, (127813/1000000)⟩, ⟨268, true, (93387/1000000)⟩, ⟨269, true, (144917/1000000)⟩, ⟨69, true, (46747/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨17, true, (7763/50000)⟩, ⟨457, true, (31989/250000)⟩, ⟨456, true, (236893/1000000)⟩, ⟨378, true, (29451/125000)⟩, ⟨368, true, (127813/1000000)⟩, ⟨268, true, (93387/1000000)⟩, ⟨269, true, (144917/1000000)⟩, ⟨69, true, (46747/250000)⟩, ⟨689, true, (11963/31250)⟩, ⟨679, true, (100449/1000000)⟩, ⟨16, true, (7763/50000)⟩, ⟨267, true, (50221/500000)⟩, ⟨247, true, (2381/6250)⟩, ⟨478, true, (52787/500000)⟩, ⟨156, true, (185511/500000)⟩, ⟨468, true, (52787/500000)⟩, ⟨134, false, (343089/500000)⟩, ⟨234, true, (7669/62500)⟩, ⟨189, true, (300093/1000000)⟩, ⟨149, true, (8731/31250)⟩, ⟨239, true, (1839/5000)⟩, ⟨34, true, (334583/1000000)⟩, ⟨24, true, (148189/500000)⟩, ⟨257, true, (4047/31250)⟩, ⟨58, true, (156647/500000)⟩, ⟨369, true, (129889/1000000)⟩, ⟨129, true, (58969/500000)⟩, ⟨248, true, (441/4000)⟩, ⟨489, true, (441/4000)⟩, ⟨13, true, (341249/1000000)⟩, ⟨289, true, (88467/125000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨14, false, (374609/500000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 29, 31, 36, 38, 39, 48, 49, 52, 61, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [32, 50, 58, 3, 20, 30], ⟨279, true, (144963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 55, 56, 2, 22, 73, 30], ⟨37, true, (11523/31250)⟩⟩, ⟨.polynomial 41, [13, 11], ⟨249, true, (707741/1000000)⟩⟩, ⟨.polynomial 42, [14, 12], ⟨289, true, (707741/1000000)⟩⟩, ⟨.polynomial 67, [77, 72, 9], ⟨28, true, (279387/1000000)⟩⟩, ⟨.polynomial 43, [76, 15, 64], ⟨13, true, (17063/50000)⟩⟩, ⟨.polynomial 44, [77, 74, 10], ⟨38, true, (313813/1000000)⟩⟩, ⟨.polynomial 45, [77, 7, 61], ⟨15, true, (17063/50000)⟩⟩]
def state61 : List Endpoint := [⟨15, true, (17063/50000)⟩, ⟨38, true, (313813/1000000)⟩, ⟨13, true, (17063/50000)⟩, ⟨28, true, (279387/1000000)⟩, ⟨289, true, (707741/1000000)⟩, ⟨249, true, (707741/1000000)⟩, ⟨37, true, (11523/31250)⟩, ⟨279, true, (144963/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 47, [75, 14, 33], ⟨239, true, (183903/500000)⟩⟩, ⟨.polynomial 0, [74, 73, 11], ⟨245, true, (422893/1000000)⟩⟩, ⟨.polynomial 48, [33, 9, 62], ⟨259, true, (367467/1000000)⟩⟩, ⟨.polynomial 49, [14, 69, 61], ⟨389, true, (52701/125000)⟩⟩, ⟨.polynomial 50, [13, 67, 66], ⟨145, true, (78489/250000)⟩⟩, ⟨.polynomial 2, [87, 9, 8, 39, 51], ⟨29, true, (23587/200000)⟩⟩, ⟨.polynomial 3, [79, 3, 11, 78, 55], ⟨269, true, (144919/1000000)⟩⟩, ⟨.polynomial 60, [80, 11, 42, 0, 54], ⟨268, true, (23347/250000)⟩⟩]
def state62 : List Endpoint := [⟨268, true, (23347/250000)⟩, ⟨269, true, (144919/1000000)⟩, ⟨29, true, (23587/200000)⟩, ⟨145, true, (78489/250000)⟩, ⟨389, true, (52701/125000)⟩, ⟨259, true, (367467/1000000)⟩, ⟨245, true, (422893/1000000)⟩, ⟨239, true, (183903/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 9, [78, 73, 77, 3, 52], ⟨148, true, (29901/200000)⟩⟩, ⟨.polynomial 62, [11, 4, 9, 79, 52], ⟨14, true, (148543/500000)⟩⟩, ⟨.polynomial 12, [11, 75, 42, 79, 52], ⟨48, true, (31099/250000)⟩⟩, ⟨.polynomial 14, [5, 38, 88, 16, 65], ⟨129, true, (5897/50000)⟩⟩, ⟨.polynomial 15, [11, 70, 16, 78, 52], ⟨279, true, (28993/200000)⟩⟩, ⟨.polynomial 63, [18, 71, 0, 49, 58], ⟨479, true, (46697/500000)⟩⟩, ⟨.polynomial 51, [49, 29, 50, 95, 19, 90, 59], ⟨46, true, (11039/100000)⟩⟩, ⟨.polynomial 16, [86, 23, 10, 21, 85, 93, 58], ⟨47, true, (205029/1000000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (205029/1000000)⟩, ⟨46, true, (11039/100000)⟩, ⟨479, true, (46697/500000)⟩, ⟨279, true, (28993/200000)⟩, ⟨129, true, (5897/50000)⟩, ⟨48, true, (31099/250000)⟩, ⟨14, true, (148543/500000)⟩, ⟨148, true, (29901/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 72, [84, 89, 38, 41, 83, 14, 64], ⟨356, true, (76847/500000)⟩⟩, ⟨.polynomial 18, [85, 98, 17, 92, 19, 89, 74], ⟨126, true, (1043/8000)⟩⟩, ⟨.polynomial 20, [81, 22, 39, 6, 9, 5, 65], ⟨178, true, (114107/1000000)⟩⟩, ⟨.polynomial 52, [54, 52, 55, 94, 24, 31, 64], ⟨346, true, (131333/1000000)⟩⟩, ⟨.polynomial 23, [46, 95, 24, 87, 8, 32, 66], ⟨369, true, (64957/500000)⟩⟩, ⟨.polynomial 53, [95, 7, 17, 41, 20, 42, 66], ⟨347, true, (118813/500000)⟩⟩, ⟨.polynomial 25, [52, 82, 27, 100, 16, 31, 76], ⟨257, true, (129527/1000000)⟩⟩, ⟨.polynomial 68, [52, 85, 93, 101, 25, 32, 78], ⟨357, true, (154397/1000000)⟩⟩]
def state64 : List Endpoint := [⟨357, true, (154397/1000000)⟩, ⟨257, true, (129527/1000000)⟩, ⟨347, true, (118813/500000)⟩, ⟨369, true, (64957/500000)⟩, ⟨346, true, (131333/1000000)⟩, ⟨178, true, (114107/1000000)⟩, ⟨126, true, (1043/8000)⟩, ⟨356, true, (76847/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [22, 40, 88, 16, 21, 47, 71], ⟨568, true, (747/3125)⟩⟩, ⟨.polynomial 70, [54, 84, 15, 91, 27, 11, 49], ⟨79, true, (6603/50000)⟩⟩, ⟨.polynomial 27, [107, 11, 99], ⟨24, true, (29639/100000)⟩⟩, ⟨.polynomial 65, [108, 103, 19], ⟨28, true, (69847/250000)⟩⟩, ⟨.polynomial 28, [107, 13, 8], ⟨34, true, (334723/1000000)⟩⟩, ⟨.polynomial 30, [13, 3, 15], ⟨49, true, (430483/1000000)⟩⟩, ⟨.polynomial 31, [108, 4, 90], ⟨59, true, (15903/50000)⟩⟩, ⟨.polynomial 33, [106, 24, 10], ⟨239, true, (367833/1000000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (367833/1000000)⟩, ⟨59, true, (15903/50000)⟩, ⟨49, true, (430483/1000000)⟩, ⟨34, true, (334723/1000000)⟩, ⟨28, true, (69847/250000)⟩, ⟨24, true, (29639/100000)⟩, ⟨79, true, (6603/50000)⟩, ⟨568, true, (747/3125)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨239, true, (367833/1000000)⟩, ⟨59, true, (15903/50000)⟩, ⟨49, true, (430483/1000000)⟩, ⟨34, true, (334723/1000000)⟩, ⟨28, true, (69847/250000)⟩, ⟨24, true, (29639/100000)⟩, ⟨79, true, (6603/50000)⟩, ⟨568, true, (747/3125)⟩, ⟨357, true, (154397/1000000)⟩, ⟨257, true, (129527/1000000)⟩, ⟨347, true, (118813/500000)⟩, ⟨369, true, (64957/500000)⟩, ⟨178, true, (114107/1000000)⟩, ⟨126, true, (1043/8000)⟩, ⟨356, true, (76847/500000)⟩, ⟨479, true, (46697/500000)⟩, ⟨279, true, (28993/200000)⟩, ⟨129, true, (5897/50000)⟩, ⟨48, true, (31099/250000)⟩, ⟨148, true, (29901/200000)⟩, ⟨268, true, (23347/250000)⟩, ⟨269, true, (144919/1000000)⟩, ⟨29, true, (23587/200000)⟩, ⟨145, true, (78489/250000)⟩, ⟨389, true, (52701/125000)⟩, ⟨245, true, (422893/1000000)⟩, ⟨15, true, (17063/50000)⟩, ⟨13, true, (17063/50000)⟩, ⟨289, true, (707741/1000000)⟩, ⟨249, true, (707741/1000000)⟩, ⟨17, true, (7763/50000)⟩, ⟨456, true, (236893/1000000)⟩, ⟨16, true, (7763/50000)⟩, ⟨248, true, (441/4000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 37, 40, 42, 50, 67, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 35, [64, 20, 7], ⟨258, true, (106357/250000)⟩⟩, ⟨.polynomial 36, [10, 17, 53], ⟨259, true, (91873/250000)⟩⟩, ⟨.polynomial 55, [12, 60, 17], ⟨349, true, (21201/50000)⟩⟩, ⟨.polynomial 66, [58, 18, 54], ⟨149, true, (139697/500000)⟩⟩, ⟨.polynomial 38, [16, 55, 54], ⟨189, true, (300107/1000000)⟩⟩, ⟨.polynomial 57, [28], ⟨134, false, (171511/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 65, 38, 77, 24, 67, 25], ⟨468, true, (105603/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 61, 37, 77, 25, 64, 26], ⟨478, true, (105603/1000000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (105603/1000000)⟩, ⟨468, true, (105603/1000000)⟩, ⟨134, false, (171511/250000)⟩, ⟨189, true, (300107/1000000)⟩, ⟨149, true, (139697/500000)⟩, ⟨349, true, (21201/50000)⟩, ⟨259, true, (91873/250000)⟩, ⟨258, true, (106357/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [53, 60, 14, 78, 13, 33, 37], ⟨247, true, (381123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 61, 15, 79, 82, 73, 30], ⟨267, true, (25111/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [55, 62, 16, 80, 14, 9, 38], ⟨278, true, (370537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 25, 75, 78, 85, 38, 37], ⟨16, true, (155263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 71, 25, 79, 41, 9, 8], ⟨469, true, (184939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 72, 26, 80, 29, 71, 64], ⟨679, true, (2009/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [57, 73, 27, 81, 42, 38, 9], ⟨689, true, (382973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [57, 46, 79, 80, 37, 17, 16], ⟨69, true, (93517/500000)⟩⟩]
def state67 : List Endpoint := [⟨69, true, (93517/500000)⟩, ⟨689, true, (382973/1000000)⟩, ⟨679, true, (2009/20000)⟩, ⟨469, true, (184939/500000)⟩, ⟨16, true, (155263/1000000)⟩, ⟨278, true, (370537/1000000)⟩, ⟨267, true, (25111/250000)⟩, ⟨247, true, (381123/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 47, 80, 81, 45, 14], ⟨269, true, (72461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [58, 4, 0, 82, 50, 45], ⟨268, true, (93389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 5, 1, 83, 84, 79, 42], ⟨368, true, (127891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 34, 35, 10, 85, 80, 43], ⟨378, true, (235987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 5, 3, 2, 45, 77, 76], ⟨456, true, (237243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 71, 37, 10, 46, 78, 77], ⟨457, true, (128027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 74, 80, 30, 49, 48, 91], ⟨17, true, (155263/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [58, 73, 81, 3, 23, 51], ⟨279, true, (18121/125000)⟩⟩]
def state68 : List Endpoint := [⟨279, true, (18121/125000)⟩, ⟨17, true, (155263/1000000)⟩, ⟨457, true, (128027/1000000)⟩, ⟨456, true, (237243/1000000)⟩, ⟨378, true, (235987/1000000)⟩, ⟨368, true, (127891/1000000)⟩, ⟨268, true, (93389/1000000)⟩, ⟨269, true, (72461/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨279, true, (18121/125000)⟩, ⟨17, true, (155263/1000000)⟩, ⟨457, true, (128027/1000000)⟩, ⟨456, true, (237243/1000000)⟩, ⟨378, true, (235987/1000000)⟩, ⟨368, true, (127891/1000000)⟩, ⟨268, true, (93389/1000000)⟩, ⟨269, true, (72461/500000)⟩, ⟨69, true, (93517/500000)⟩, ⟨689, true, (382973/1000000)⟩, ⟨679, true, (2009/20000)⟩, ⟨16, true, (155263/1000000)⟩, ⟨267, true, (25111/250000)⟩, ⟨247, true, (381123/1000000)⟩, ⟨478, true, (105603/1000000)⟩, ⟨468, true, (105603/1000000)⟩, ⟨134, false, (171511/250000)⟩, ⟨189, true, (300107/1000000)⟩, ⟨149, true, (139697/500000)⟩, ⟨34, true, (334723/1000000)⟩, ⟨24, true, (29639/100000)⟩, ⟨257, true, (129527/1000000)⟩, ⟨369, true, (64957/500000)⟩, ⟨129, true, (5897/50000)⟩, ⟨13, true, (17063/50000)⟩, ⟨248, true, (441/4000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (865753/1000000)⟩, ⟨345, false, (468833/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 27, 29, 33, 35, 41, 51, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 42, 43, 2, 19, 60, 24], ⟨37, true, (46103/125000)⟩⟩, ⟨.polynomial 41, [13, 11], ⟨249, true, (22117/31250)⟩⟩, ⟨.polynomial 42, [14, 12], ⟨289, true, (22117/31250)⟩⟩, ⟨.polynomial 67, [64, 59, 9], ⟨28, true, (279389/1000000)⟩⟩, ⟨.polynomial 43, [63, 15, 51], ⟨13, true, (341263/1000000)⟩⟩, ⟨.polynomial 45, [63, 6, 47], ⟨15, true, (341263/1000000)⟩⟩, ⟨.polynomial 47, [61, 13, 28], ⟨239, true, (91959/250000)⟩⟩, ⟨.polynomial 0, [60, 59, 10], ⟨245, true, (423243/1000000)⟩⟩]
def state69 : List Endpoint := [⟨245, true, (423243/1000000)⟩, ⟨239, true, (91959/250000)⟩, ⟨15, true, (341263/1000000)⟩, ⟨13, true, (341263/1000000)⟩, ⟨28, true, (279389/1000000)⟩, ⟨289, true, (22117/31250)⟩, ⟨249, true, (22117/31250)⟩, ⟨37, true, (46103/125000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 48, [29, 8, 48], ⟨259, true, (73499/200000)⟩⟩, ⟨.polynomial 49, [13, 55, 47], ⟨389, true, (421987/1000000)⟩⟩, ⟨.polynomial 50, [12, 53, 52], ⟨145, true, (314027/1000000)⟩⟩, ⟨.polynomial 2, [73, 8, 7, 34, 42], ⟨29, true, (7371/62500)⟩⟩, ⟨.polynomial 3, [65, 3, 10, 64, 45], ⟨269, true, (144923/1000000)⟩⟩, ⟨.polynomial 8, [38, 57, 11, 58, 46], ⟨489, true, (110251/1000000)⟩⟩, ⟨.polynomial 9, [64, 59, 63, 3, 43], ⟨148, true, (149519/1000000)⟩⟩, ⟨.polynomial 62, [10, 4, 9, 65, 43], ⟨14, true, (74279/250000)⟩⟩]
def state70 : List Endpoint := [⟨14, true, (74279/250000)⟩, ⟨148, true, (149519/1000000)⟩, ⟨489, true, (110251/1000000)⟩, ⟨269, true, (144923/1000000)⟩, ⟨29, true, (7371/62500)⟩, ⟨145, true, (314027/1000000)⟩, ⟨389, true, (421987/1000000)⟩, ⟨259, true, (73499/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 13, [70, 2, 13, 65, 43], ⟨248, true, (110251/1000000)⟩⟩, ⟨.polynomial 14, [5, 35, 74, 15, 53], ⟨129, true, (117941/1000000)⟩⟩, ⟨.polynomial 15, [11, 56, 15, 64, 45], ⟨279, true, (144969/1000000)⟩⟩, ⟨.polynomial 63, [17, 57, 0, 5, 49], ⟨479, true, (18679/200000)⟩⟩, ⟨.polynomial 51, [3, 28, 6, 81, 18, 76, 50], ⟨46, true, (27599/250000)⟩⟩, ⟨.polynomial 16, [72, 22, 10, 20, 71, 79, 49], ⟨47, true, (51273/250000)⟩⟩, ⟨.polynomial 18, [70, 83, 16, 77, 17, 74, 59], ⟨126, true, (16297/125000)⟩⟩, ⟨.polynomial 20, [66, 20, 37, 5, 8, 4, 55], ⟨178, true, (57057/500000)⟩⟩]
def state71 : List Endpoint := [⟨178, true, (57057/500000)⟩, ⟨126, true, (16297/125000)⟩, ⟨47, true, (51273/250000)⟩, ⟨46, true, (27599/250000)⟩, ⟨479, true, (18679/200000)⟩, ⟨279, true, (144969/1000000)⟩, ⟨129, true, (117941/1000000)⟩, ⟨248, true, (110251/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 52, [7, 46, 10, 79, 22, 29, 54], ⟨346, true, (657/5000)⟩⟩, ⟨.polynomial 23, [42, 80, 22, 72, 7, 30, 56], ⟨369, true, (129927/1000000)⟩⟩, ⟨.polynomial 53, [80, 6, 16, 39, 19, 40, 56], ⟨347, true, (47577/200000)⟩⟩, ⟨.polynomial 25, [47, 67, 25, 85, 15, 29, 63], ⟨257, true, (129539/1000000)⟩⟩, ⟨.polynomial 54, [20, 37, 72, 34, 19, 43, 60], ⟨568, true, (59821/250000)⟩⟩, ⟨.polynomial 70, [48, 68, 13, 75, 24, 9, 45], ⟨79, true, (13211/100000)⟩⟩, ⟨.polynomial 27, [91, 9, 83], ⟨24, true, (74099/250000)⟩⟩, ⟨.polynomial 28, [90, 10, 6], ⟨34, true, (83699/250000)⟩⟩]
def state72 : List Endpoint := [⟨34, true, (83699/250000)⟩, ⟨24, true, (74099/250000)⟩, ⟨79, true, (13211/100000)⟩, ⟨568, true, (59821/250000)⟩, ⟨257, true, (129539/1000000)⟩, ⟨347, true, (47577/200000)⟩, ⟨369, true, (129927/1000000)⟩, ⟨346, true, (657/5000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨34, true, (83699/250000)⟩, ⟨24, true, (74099/250000)⟩, ⟨79, true, (13211/100000)⟩, ⟨568, true, (59821/250000)⟩, ⟨257, true, (129539/1000000)⟩, ⟨347, true, (47577/200000)⟩, ⟨369, true, (129927/1000000)⟩, ⟨178, true, (57057/500000)⟩, ⟨126, true, (16297/125000)⟩, ⟨47, true, (51273/250000)⟩, ⟨479, true, (18679/200000)⟩, ⟨279, true, (144969/1000000)⟩, ⟨129, true, (117941/1000000)⟩, ⟨248, true, (110251/1000000)⟩, ⟨489, true, (110251/1000000)⟩, ⟨269, true, (144923/1000000)⟩, ⟨29, true, (7371/62500)⟩, ⟨145, true, (314027/1000000)⟩, ⟨389, true, (421987/1000000)⟩, ⟨245, true, (423243/1000000)⟩, ⟨15, true, (341263/1000000)⟩, ⟨13, true, (341263/1000000)⟩, ⟨28, true, (279389/1000000)⟩, ⟨289, true, (22117/31250)⟩, ⟨249, true, (22117/31250)⟩, ⟨456, true, (237243/1000000)⟩, ⟨268, true, (93389/1000000)⟩, ⟨267, true, (25111/250000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (865753/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 35, 38, 44, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 30, [9, 2, 10], ⟨49, true, (430597/1000000)⟩⟩, ⟨.polynomial 31, [56, 3, 40], ⟨59, true, (31811/100000)⟩⟩, ⟨.polynomial 33, [54, 17, 8], ⟨239, true, (7357/20000)⟩⟩, ⟨.polynomial 35, [52, 29, 6], ⟨258, true, (425673/1000000)⟩⟩, ⟨.polynomial 36, [8, 15, 43], ⟨259, true, (91877/250000)⟩⟩, ⟨.polynomial 55, [10, 50, 15], ⟨349, true, (10607/25000)⟩⟩, ⟨.polynomial 66, [48, 16, 44], ⟨149, true, (55879/200000)⟩⟩, ⟨.polynomial 38, [14, 45, 44], ⟨189, true, (150057/500000)⟩⟩]
def state73 : List Endpoint := [⟨189, true, (150057/500000)⟩, ⟨149, true, (55879/200000)⟩, ⟨349, true, (10607/25000)⟩, ⟨259, true, (91877/250000)⟩, ⟨258, true, (425673/1000000)⟩, ⟨239, true, (7357/20000)⟩, ⟨59, true, (31811/100000)⟩, ⟨49, true, (430597/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 57, [25], ⟨134, false, (685973/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [44, 48, 11, 64, 10, 28, 33], ⟨247, true, (381209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [45, 49, 12, 65, 32, 6, 33], ⟨278, true, (370599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 57, 19, 63, 35, 5, 4], ⟨469, true, (92483/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 58, 20, 64, 23, 57, 50], ⟨679, true, (100451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [47, 59, 21, 65, 36, 31, 5], ⟨689, true, (76611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [47, 39, 63, 64, 30, 13, 12], ⟨69, true, (187057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 40, 64, 65, 39, 10], ⟨269, true, (5797/40000)⟩⟩]
def state74 : List Endpoint := [⟨269, true, (5797/40000)⟩, ⟨69, true, (187057/1000000)⟩, ⟨689, true, (76611/200000)⟩, ⟨679, true, (100451/1000000)⟩, ⟨469, true, (92483/250000)⟩, ⟨278, true, (370599/1000000)⟩, ⟨247, true, (381209/1000000)⟩, ⟨134, false, (685973/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [48, 4, 0, 66, 67, 63, 34], ⟨368, true, (127931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 27, 28, 7, 68, 64, 35], ⟨378, true, (47237/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 4, 2, 44, 37, 62, 61], ⟨456, true, (237427/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 56, 30, 8, 38, 63, 62], ⟨457, true, (2001/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 57, 65, 2, 17, 43], ⟨279, true, (144971/1000000)⟩⟩, ⟨.polynomial 41, [48, 8], ⟨249, true, (141549/200000)⟩⟩, ⟨.polynomial 42, [49, 9], ⟨289, true, (141549/200000)⟩⟩, ⟨.polynomial 44, [79, 76, 6], ⟨38, true, (313931/1000000)⟩⟩]
def state75 : List Endpoint := [⟨38, true, (313931/1000000)⟩, ⟨289, true, (141549/200000)⟩, ⟨249, true, (141549/200000)⟩, ⟨279, true, (144971/1000000)⟩, ⟨457, true, (2001/15625)⟩, ⟨456, true, (237427/1000000)⟩, ⟨378, true, (47237/200000)⟩, ⟨368, true, (127931/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨38, true, (313931/1000000)⟩, ⟨289, true, (141549/200000)⟩, ⟨249, true, (141549/200000)⟩, ⟨279, true, (144971/1000000)⟩, ⟨457, true, (2001/15625)⟩, ⟨456, true, (237427/1000000)⟩, ⟨378, true, (47237/200000)⟩, ⟨368, true, (127931/1000000)⟩, ⟨269, true, (5797/40000)⟩, ⟨69, true, (187057/1000000)⟩, ⟨134, false, (685973/1000000)⟩, ⟨189, true, (150057/500000)⟩, ⟨34, true, (83699/250000)⟩, ⟨24, true, (74099/250000)⟩, ⟨479, true, (18679/200000)⟩, ⟨129, true, (117941/1000000)⟩, ⟨248, true, (110251/1000000)⟩, ⟨489, true, (110251/1000000)⟩, ⟨15, true, (341263/1000000)⟩, ⟨13, true, (341263/1000000)⟩, ⟨28, true, (279389/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (865753/1000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨128, false, (9212427918821/11000000000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 24, 25, 34, 36, 37, 38, 44, 45, 46, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 0, [40, 39, 5], ⟨245, true, (423427/1000000)⟩⟩, ⟨.polynomial 49, [7, 36, 30], ⟨389, true, (84437/200000)⟩⟩, ⟨.polynomial 50, [6, 36, 35], ⟨145, true, (19629/62500)⟩⟩, ⟨.polynomial 2, [50, 4, 23, 18, 27], ⟨29, true, (117937/1000000)⟩⟩, ⟨.polynomial 62, [23, 1, 22, 42, 26], ⟨14, true, (297131/1000000)⟩⟩, ⟨.polynomial 51, [21, 14, 22, 51, 7, 48, 28], ⟨46, true, (110399/1000000)⟩⟩, ⟨.polynomial 23, [17, 48, 7, 42, 21, 13, 30], ⟨369, true, (64967/500000)⟩⟩, ⟨.polynomial 25, [20, 38, 9, 52, 3, 11, 35], ⟨257, true, (25909/200000)⟩⟩]
def state76 : List Endpoint := [⟨257, true, (25909/200000)⟩, ⟨369, true, (64967/500000)⟩, ⟨46, true, (110399/1000000)⟩, ⟨14, true, (297131/1000000)⟩, ⟨29, true, (117937/1000000)⟩, ⟨145, true, (19629/62500)⟩, ⟨389, true, (84437/200000)⟩, ⟨245, true, (423427/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 70, [20, 38, 3, 43, 27, 22, 18], ⟨79, true, (26427/200000)⟩⟩, ⟨.polynomial 27, [55, 3, 49], ⟨24, true, (296399/1000000)⟩⟩, ⟨.polynomial 31, [55, 1, 41], ⟨59, true, (63627/200000)⟩⟩, ⟨.polynomial 33, [53, 19, 4], ⟨239, true, (367859/1000000)⟩⟩, ⟨.polynomial 36, [4, 15, 43], ⟨259, true, (91879/250000)⟩⟩, ⟨.polynomial 57, [10], ⟨134, false, (42871/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 45, 5, 59, 4, 13, 16], ⟨247, true, (381253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [41, 20, 54, 55, 17, 2], ⟨269, true, (72463/500000)⟩⟩]
def state77 : List Endpoint := [⟨269, true, (72463/500000)⟩, ⟨247, true, (381253/1000000)⟩, ⟨134, false, (42871/62500)⟩, ⟨259, true, (91879/250000)⟩, ⟨239, true, (367859/1000000)⟩, ⟨59, true, (63627/200000)⟩, ⟨24, true, (296399/1000000)⟩, ⟨79, true, (26427/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨269, true, (72463/500000)⟩, ⟨247, true, (381253/1000000)⟩, ⟨134, false, (42871/62500)⟩, ⟨259, true, (91879/250000)⟩, ⟨239, true, (367859/1000000)⟩, ⟨59, true, (63627/200000)⟩, ⟨389, true, (84437/200000)⟩, ⟨38, true, (313931/1000000)⟩, ⟨289, true, (141549/200000)⟩, ⟨279, true, (144971/1000000)⟩, ⟨479, true, (18679/200000)⟩, ⟨389, false, (69/100)⟩, ⟨249, false, (875879/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 14, 16, 17, 19, 30, 37, 41, 45, 47, 48, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [12, 10, 9, 1, 21, 19, 6], ⟨378, true, (236287/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [12, 14, 18, 0, 5, 9], ⟨279, true, (36243/250000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (36243/250000)⟩, ⟨378, true, (236287/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-313931/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-63627/200000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-367859/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-141549/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-91879/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((42871/62500),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-72463/500000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-36243/250000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (313931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((313931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (63627/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((63627/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (367859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((367859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (141549/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((141549/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (91879/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((91879/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (42871/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((42871/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (72463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((72463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (36243/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((36243/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]

def terminalBox : Box := [((64187/500000),(226051/500000)), ((62573/500000),(482289/1000000)), ((266817/500000),(212211/250000)), ((425213/1000000),(201881/250000)), ((266789/500000),(212211/250000)), ((13697/25000),(435753/500000)), ((10819/40000),(77217/125000)), ((64187/500000),(108931/250000)), ((270051/1000000),(618381/1000000)), ((1763/3125),(871737/1000000)), ((104103/125000),1), ((48067/250000),(31657/55000)), ((62573/500000),(60329/125000)), ((202231/250000),1)]

def box0 : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(248947/500000)), ((531167/1000000),(431993/500000)), ((42471/100000),(817747/1000000)), ((531167/1000000),(865753/1000000)), ((2683/5000),(874609/1000000)), ((134077/500000),(635299/1000000)), ((125391/1000000),(441669/1000000)), ((240169/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((415933/500000),1), ((91001/500000),(31657/55000)), ((124121/1000000),(498237/1000000)), ((808039/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(91001/500000)⟩, ⟨1,12,false,(62751/125000)⟩, ⟨2,1,false,(248947/500000)⟩, ⟨3,10,true,(415933/500000)⟩, ⟨3,13,true,(808039/1000000)⟩, ⟨4,12,false,(498237/1000000)⟩, ⟨5,2,false,(431993/500000)⟩, ⟨6,3,false,(817747/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmppmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62849/500000),(2317/5000)), ((124121/1000000),(248947/500000)), ((531167/1000000),(170743/200000)), ((42471/100000),(817747/1000000)), ((531167/1000000),(431993/500000)), ((2683/5000),(874609/1000000)), ((269047/1000000),(316741/500000)), ((62849/500000),(220733/500000)), ((269093/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((415933/500000),1), ((91001/500000),(31657/55000)), ((124121/1000000),(498237/1000000)), ((808039/1000000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(62849/500000)⟩, ⟨8,6,false,(316741/500000)⟩, ⟨9,6,true,(269047/1000000)⟩, ⟨10,8,true,(269093/1000000)⟩, ⟨11,7,false,(220733/500000)⟩, ⟨12,4,false,(431993/500000)⟩, ⟨13,0,true,(62849/500000)⟩, ⟨14,2,false,(170743/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62849/500000),(455471/1000000)), ((4981/40000),(248947/500000)), ((532533/1000000),(170743/200000)), ((26557/62500),(817747/1000000)), ((531167/1000000),(170743/200000)), ((544271/1000000),(218133/250000)), ((269047/1000000),(316741/500000)), ((62849/500000),(220733/500000)), ((269093/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((415933/500000),1), ((91001/500000),(31657/55000)), ((4981/40000),(498237/1000000)), ((808039/1000000),1)]
def cutGroup2 : List Cut := [⟨15,4,false,(170743/200000)⟩, ⟨16,5,false,(218133/250000)⟩, ⟨17,12,true,(4981/40000)⟩, ⟨18,1,true,(4981/40000)⟩, ⟨19,3,true,(26557/62500)⟩, ⟨20,2,true,(532533/1000000)⟩, ⟨20,5,true,(544271/1000000)⟩, ⟨21,0,false,(455471/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63769/500000),(455471/1000000)), ((124833/1000000),(15183/31250)), ((532533/1000000),(170743/200000)), ((26557/62500),(817747/1000000)), ((531707/1000000),(170743/200000)), ((544271/1000000),(218133/250000)), ((269047/1000000),(316741/500000)), ((62849/500000),(220733/500000)), ((269093/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((416289/500000),1), ((47421/250000),(31657/55000)), ((124833/1000000),(19563/40000)), ((808039/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(531707/1000000)⟩, ⟨22,0,true,(63769/500000)⟩, ⟨23,1,true,(124833/1000000)⟩, ⟨0,11,true,(47421/250000)⟩, ⟨1,12,false,(19563/40000)⟩, ⟨24,12,true,(124833/1000000)⟩, ⟨2,1,false,(15183/31250)⟩, ⟨3,10,true,(416289/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63769/500000),(455471/1000000)), ((124833/1000000),(15183/31250)), ((532533/1000000),(425963/500000)), ((26557/62500),(810293/1000000)), ((531707/1000000),(170743/200000)), ((544271/1000000),(109051/125000)), ((269759/1000000),(310211/500000)), ((63953/500000),(220733/500000)), ((269093/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((416289/500000),1), ((47421/250000),(31657/55000)), ((124833/1000000),(486199/1000000)), ((808697/1000000),1)]
def cutGroup4 : List Cut := [⟨3,13,true,(808697/1000000)⟩, ⟨4,12,false,(486199/1000000)⟩, ⟨5,2,false,(425963/500000)⟩, ⟨6,3,false,(810293/1000000)⟩, ⟨25,5,false,(109051/125000)⟩, ⟨7,7,true,(63953/500000)⟩, ⟨8,6,false,(310211/500000)⟩, ⟨9,6,true,(269759/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63769/500000),(455471/1000000)), ((124833/1000000),(15183/31250)), ((532533/1000000),(425963/500000)), ((425061/1000000),(810293/1000000)), ((531707/1000000),(425963/500000)), ((544271/1000000),(109051/125000)), ((134937/500000),(310211/500000)), ((63953/500000),(436991/1000000)), ((53961/200000),(62227/100000)), ((280721/500000),(109051/125000)), ((416289/500000),1), ((47421/250000),(31657/55000)), ((124833/1000000),(486199/1000000)), ((808697/1000000),1)]
def cutGroup5 : List Cut := [⟨26,9,false,(109051/125000)⟩, ⟨10,8,true,(53961/200000)⟩, ⟨27,9,true,(280721/500000)⟩, ⟨28,8,false,(62227/100000)⟩, ⟨11,7,false,(436991/1000000)⟩, ⟨29,6,true,(134937/500000)⟩, ⟨12,4,false,(425963/500000)⟩, ⟨30,3,true,(425061/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63953/500000),(455471/1000000)), ((125021/1000000),(15183/31250)), ((533381/1000000),(212537/250000)), ((425153/1000000),(810293/1000000)), ((531707/1000000),(212537/250000)), ((544271/1000000),(43589/50000)), ((134937/500000),(310211/500000)), ((63953/500000),(436991/1000000)), ((53961/200000),(62227/100000)), ((280721/500000),(109051/125000)), ((416289/500000),1), ((47421/250000),(31657/55000)), ((125021/1000000),(486199/1000000)), ((808697/1000000),1)]
def cutGroup6 : List Cut := [⟨13,0,true,(63953/500000)⟩, ⟨14,2,false,(212537/250000)⟩, ⟨15,4,false,(212537/250000)⟩, ⟨16,5,false,(43589/50000)⟩, ⟨17,12,true,(125021/1000000)⟩, ⟨18,1,true,(125021/1000000)⟩, ⟨19,3,true,(425153/1000000)⟩, ⟨20,2,true,(533381/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128253/1000000),(453001/1000000)), ((125079/1000000),(15183/31250)), ((533381/1000000),(212537/250000)), ((425153/1000000),(810293/1000000)), ((266617/500000),(212537/250000)), ((68369/125000),(43589/50000)), ((134937/500000),(310211/500000)), ((63953/500000),(436991/1000000)), ((53961/200000),(62227/100000)), ((280721/500000),(109051/125000)), ((416289/500000),1), ((48067/250000),(31657/55000)), ((125079/1000000),(485209/1000000)), ((808697/1000000),1)]
def cutGroup7 : List Cut := [⟨20,5,true,(68369/125000)⟩, ⟨21,0,false,(453001/1000000)⟩, ⟨21,4,true,(266617/500000)⟩, ⟨22,0,true,(128253/1000000)⟩, ⟨23,1,true,(125079/1000000)⟩, ⟨0,11,true,(48067/250000)⟩, ⟨1,12,false,(485209/1000000)⟩, ⟨24,12,true,(125079/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128253/1000000),(453001/1000000)), ((125079/1000000),(482289/1000000)), ((533381/1000000),(849521/1000000)), ((425153/1000000),(201881/250000)), ((266617/500000),(212537/250000)), ((68369/125000),(871737/1000000)), ((134937/500000),(310211/500000)), ((64187/500000),(436991/1000000)), ((53961/200000),(62227/100000)), ((280721/500000),(109051/125000)), ((104103/125000),1), ((48067/250000),(31657/55000)), ((125079/1000000),(60329/125000)), ((202231/250000),1)]
def cutGroup8 : List Cut := [⟨2,1,false,(482289/1000000)⟩, ⟨3,10,true,(104103/125000)⟩, ⟨3,13,true,(202231/250000)⟩, ⟨4,12,false,(60329/125000)⟩, ⟨5,2,false,(849521/1000000)⟩, ⟨6,3,false,(201881/250000)⟩, ⟨25,5,false,(871737/1000000)⟩, ⟨7,7,true,(64187/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128253/1000000),(453001/1000000)), ((125079/1000000),(482289/1000000)), ((533381/1000000),(849521/1000000)), ((425153/1000000),(201881/250000)), ((266617/500000),(212537/250000)), ((68369/125000),(871737/1000000)), ((10819/40000),(77217/125000)), ((64187/500000),(108931/250000)), ((270051/1000000),(618381/1000000)), ((1763/3125),(871737/1000000)), ((104103/125000),1), ((48067/250000),(31657/55000)), ((125079/1000000),(60329/125000)), ((202231/250000),1)]
def cutGroup9 : List Cut := [⟨8,6,false,(77217/125000)⟩, ⟨9,6,true,(54001/200000)⟩, ⟨26,9,false,(871737/1000000)⟩, ⟨10,8,true,(270051/1000000)⟩, ⟨27,9,true,(1763/3125)⟩, ⟨28,8,false,(618381/1000000)⟩, ⟨11,7,false,(108931/250000)⟩, ⟨29,6,true,(10819/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((64187/500000),(453001/1000000)), ((62573/500000),(482289/1000000)), ((533381/1000000),(212211/250000)), ((425181/1000000),(201881/250000)), ((266617/500000),(212211/250000)), ((68369/125000),(435753/500000)), ((10819/40000),(77217/125000)), ((64187/500000),(108931/250000)), ((270051/1000000),(618381/1000000)), ((1763/3125),(871737/1000000)), ((104103/125000),1), ((48067/250000),(31657/55000)), ((62573/500000),(60329/125000)), ((202231/250000),1)]
def cutGroup10 : List Cut := [⟨12,4,false,(849521/1000000)⟩, ⟨30,3,true,(425181/1000000)⟩, ⟨13,0,true,(64187/500000)⟩, ⟨14,2,false,(212211/250000)⟩, ⟨15,4,false,(212211/250000)⟩, ⟨16,5,false,(435753/500000)⟩, ⟨17,12,true,(62573/500000)⟩, ⟨18,1,true,(62573/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,3,true,(425213/1000000)⟩, ⟨20,2,true,(266817/500000)⟩, ⟨20,5,true,(13697/25000)⟩, ⟨21,0,false,(226051/500000)⟩, ⟨21,4,true,(266789/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
    (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-90944277987/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-714696321/20000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-93318600897/5500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-38103413/400000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-21780367953/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-31720293657/275000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4547522261/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13748331131/100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-23133821877/275000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((15057953549/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((30979023/781250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨349, false, (24882183241/31250000000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨14, false, (185783/250000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨34, false, (94224979021/125000000000)⟩, ⟨24, false, (311759060479/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (126734811/976562500)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (183272032579/1000000000000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨345, true, (37789/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (68147993/195312500)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5549314049/31250000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (361849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((361849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (3206487849/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((3206487849/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (212211/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((212211/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (24882183241/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((24882183241/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (14575350667/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((14575350667/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437427/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437427/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2294798748941/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2294798748941/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437427/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437427/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (157676787297/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((157676787297/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (361849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((361849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (157698498237/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((157698498237/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (39425196213/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((39425196213/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (417238893253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((417238893253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (185783/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((185783/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (39425196213/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39425196213/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (212211/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((212211/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (94224979021/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((94224979021/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (311759060479/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((311759060479/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (126734811/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-126734811/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33349074729/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33349074729/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (183272032579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-183272032579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (110938713263/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-110938713263/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (37789/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-37789/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (68147993/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-68147993/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (95232879117/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-95232879117/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (33350542643/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-33350542643/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5549314049/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5549314049/31250000000))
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,8,9⟩
def clause : Clause := [[(-1,[245, 289]), (-1,[248, 259]), (1,[249, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [54, 50, 35], ⟨245, true, (4934/15625)⟩⟩, ⟨.polynomial 1, [44, 39, 28], ⟨349, true, (46159/125000)⟩⟩, ⟨.polynomial 2, [71, 48, 69, 50, 9], ⟨29, true, (54219/500000)⟩⟩, ⟨.polynomial 3, [59, 55, 58, 56, 9], ⟨234, true, (103433/1000000)⟩⟩, ⟨.polynomial 4, [58, 53, 56, 54, 13], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [4, 51, 58, 54, 13], ⟨258, true, (56031/200000)⟩⟩, ⟨.polynomial 6, [72, 48, 69, 51, 24], ⟨358, true, (6089/50000)⟩⟩, ⟨.polynomial 7, [73, 47, 71, 48, 23], ⟨356, true, (157337/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (157337/1000000)⟩, ⟨358, true, (6089/50000)⟩, ⟨258, true, (56031/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103433/1000000)⟩, ⟨29, true, (54219/500000)⟩, ⟨349, true, (46159/125000)⟩, ⟨245, true, (4934/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 1, 71, 49, 25], ⟨138, true, (107703/500000)⟩⟩, ⟨.polynomial 9, [5, 35, 61, 51, 13], ⟨248, true, (4657/50000)⟩⟩, ⟨.polynomial 10, [0, 42, 62, 43, 19], ⟨489, true, (26523/250000)⟩⟩, ⟨.polynomial 11, [55, 44, 53, 47, 16], ⟨148, true, (144113/1000000)⟩⟩, ⟨.polynomial 12, [78, 37, 73, 53, 25], ⟨357, true, (157337/1000000)⟩⟩, ⟨.polynomial 13, [78, 43, 72, 57, 28], ⟨139, true, (160281/1000000)⟩⟩, ⟨.polynomial 14, [77, 47, 74, 56, 16], ⟨48, true, (24937/200000)⟩⟩, ⟨.polynomial 15, [71, 4, 61, 57, 15], ⟨248, true, (53919/500000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (53919/500000)⟩, ⟨48, true, (24937/200000)⟩, ⟨139, true, (160281/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨148, true, (144113/1000000)⟩, ⟨489, true, (26523/250000)⟩, ⟨248, true, (4657/50000)⟩, ⟨138, true, (107703/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 46, 75, 68, 30], ⟨129, true, (113599/1000000)⟩⟩, ⟨.polynomial 17, [72, 37, 63, 55, 17], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 18, [39, 90, 64, 83, 1, 81, 25], ⟨39, true, (301109/1000000)⟩⟩, ⟨.polynomial 19, [39, 85, 56, 80, 57, 79, 31], ⟨378, true, (170861/1000000)⟩⟩, ⟨.polynomial 20, [85, 70, 60, 90, 84, 71, 31], ⟨16, true, (103511/1000000)⟩⟩, ⟨.polynomial 21, [62, 89, 83, 78, 86, 71, 38], ⟨126, true, (59797/500000)⟩⟩, ⟨.polynomial 22, [51, 19, 80, 74, 7, 17, 28], ⟨46, true, (12999/125000)⟩⟩, ⟨.polynomial 23, [54, 69, 51, 6, 11, 5, 31], ⟨178, true, (107453/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (107453/1000000)⟩, ⟨46, true, (12999/125000)⟩, ⟨126, true, (59797/500000)⟩, ⟨16, true, (103511/1000000)⟩, ⟨378, true, (170861/1000000)⟩, ⟨39, true, (301109/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (113599/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 64, 74, 68, 78, 65, 34], ⟨456, true, (95337/500000)⟩⟩, ⟨.polynomial 25, [75, 16, 72, 66, 19, 65, 35], ⟨568, true, (151751/1000000)⟩⟩, ⟨.polynomial 26, [47, 83, 72, 66, 9, 65, 33], ⟨369, true, (60549/500000)⟩⟩, ⟨.polynomial 27, [89, 65, 52, 8, 88, 13, 28], ⟨17, true, (19029/200000)⟩⟩, ⟨.polynomial 28, [99, 51, 80, 89, 25, 62, 42], ⟨257, true, (60261/500000)⟩⟩, ⟨.polynomial 29, [95, 51, 91, 67, 94, 52, 32], ⟨79, true, (119597/1000000)⟩⟩, ⟨.polynomial 30, [98, 7, 84], ⟨24, true, (36249/125000)⟩⟩, ⟨.polynomial 31, [95, 10, 71], ⟨13, true, (289511/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (289511/1000000)⟩, ⟨24, true, (36249/125000)⟩, ⟨79, true, (119597/1000000)⟩, ⟨257, true, (60261/500000)⟩, ⟨17, true, (19029/200000)⟩, ⟨369, true, (60549/500000)⟩, ⟨568, true, (151751/1000000)⟩, ⟨456, true, (95337/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (289511/1000000)⟩, ⟨24, true, (36249/125000)⟩, ⟨79, true, (119597/1000000)⟩, ⟨257, true, (60261/500000)⟩, ⟨17, true, (19029/200000)⟩, ⟨369, true, (60549/500000)⟩, ⟨568, true, (151751/1000000)⟩, ⟨456, true, (95337/500000)⟩, ⟨178, true, (107453/1000000)⟩, ⟨126, true, (59797/500000)⟩, ⟨16, true, (103511/1000000)⟩, ⟨378, true, (170861/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (113599/1000000)⟩, ⟨248, true, (53919/500000)⟩, ⟨48, true, (24937/200000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨148, true, (144113/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨349, true, (46159/125000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨24, false, (311759060479/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨345, true, (37789/250000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 24, 27, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 55, 56, 57, 59, 62, 63, 64, 65, 68, 70, 72, 73, 74, 76, 77, 78, 79, 82, 84, 86, 88, 89, 90, 91, 92, 93, 96, 98, 99, 100, 101, 104] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 4, 42], ⟨15, true, (56229/200000)⟩⟩, ⟨.polynomial 33, [62, 20, 6], ⟨239, true, (345241/1000000)⟩⟩, ⟨.polynomial 34, [61, 59, 9], ⟨245, true, (188337/500000)⟩⟩, ⟨.polynomial 35, [60, 59, 9], ⟨258, true, (337751/1000000)⟩⟩, ⟨.polynomial 36, [7, 16, 44], ⟨259, true, (68933/200000)⟩⟩, ⟨.polynomial 37, [16, 54, 43], ⟨389, true, (356861/1000000)⟩⟩, ⟨.polynomial 38, [14, 45, 44], ⟨189, true, (293453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 57, 17, 73, 22, 59, 24], ⟨468, true, (105207/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (105207/1000000)⟩, ⟨189, true, (293453/1000000)⟩, ⟨389, true, (356861/1000000)⟩, ⟨259, true, (68933/200000)⟩, ⟨258, true, (337751/1000000)⟩, ⟨245, true, (188337/500000)⟩, ⟨239, true, (345241/1000000)⟩, ⟨15, true, (56229/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [41, 50, 12, 73, 23, 55, 25], ⟨478, true, (105207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 49, 11, 74, 10, 6, 67], ⟨247, true, (36599/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [42, 50, 12, 75, 79, 67, 29], ⟨267, true, (98623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [43, 51, 13, 76, 79, 7, 66], ⟨278, true, (351323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 30, 69, 73, 82, 12, 11], ⟨16, true, (14243/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [43, 63, 22, 74, 10, 67, 61], ⟨456, true, (10163/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 64, 23, 75, 72, 34, 58], ⟨469, true, (35731/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 65, 24, 76, 27, 64, 54], ⟨679, true, (1541/15625)⟩⟩]
def state5 : List Endpoint := [⟨679, true, (1541/15625)⟩, ⟨469, true, (35731/100000)⟩, ⟨456, true, (10163/50000)⟩, ⟨16, true, (14243/100000)⟩, ⟨278, true, (351323/1000000)⟩, ⟨267, true, (98623/1000000)⟩, ⟨247, true, (36599/100000)⟩, ⟨478, true, (105207/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [46, 66, 25, 77, 71, 10, 9], ⟨689, true, (182269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [46, 3, 74, 76, 75, 12], ⟨269, true, (139993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [46, 3, 0, 77, 78, 70, 12], ⟨368, true, (121049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [47, 62, 31, 9, 79, 71, 13], ⟨378, true, (25423/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [46, 3, 2, 76, 17, 67, 66], ⟨456, true, (105601/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [47, 59, 33, 9, 18, 68, 67], ⟨457, true, (24631/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 62, 71, 38, 22, 21, 85], ⟨17, true, (14243/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 61, 72, 3, 21, 78], ⟨279, true, (140071/1000000)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (140071/1000000)⟩, ⟨17, true, (14243/100000)⟩, ⟨457, true, (24631/200000)⟩, ⟨456, true, (105601/500000)⟩, ⟨378, true, (25423/125000)⟩, ⟨368, true, (121049/1000000)⟩, ⟨269, true, (139993/1000000)⟩, ⟨689, true, (182269/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [13, 8], ⟨249, true, (704097/1000000)⟩⟩, ⟨.polynomial 40, [14, 9], ⟨289, true, (704097/1000000)⟩⟩, ⟨.polynomial 41, [92, 13, 76], ⟨13, true, (32843/100000)⟩⟩, ⟨.polynomial 42, [93, 89, 8], ⟨38, true, (307049/1000000)⟩⟩, ⟨.polynomial 43, [93, 5, 70], ⟨15, true, (32843/100000)⟩⟩, ⟨.polynomial 44, [90, 11, 34], ⟨239, true, (354091/1000000)⟩⟩, ⟨.polynomial 0, [89, 87, 9], ⟨245, true, (198601/500000)⟩⟩, ⟨.polynomial 45, [34, 7, 71], ⟨259, true, (353593/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (353593/1000000)⟩, ⟨245, true, (198601/500000)⟩, ⟨239, true, (354091/1000000)⟩, ⟨15, true, (32843/100000)⟩, ⟨38, true, (307049/1000000)⟩, ⟨13, true, (32843/100000)⟩, ⟨289, true, (704097/1000000)⟩, ⟨249, true, (704097/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (353593/1000000)⟩, ⟨245, true, (198601/500000)⟩, ⟨239, true, (354091/1000000)⟩, ⟨15, true, (32843/100000)⟩, ⟨38, true, (307049/1000000)⟩, ⟨13, true, (32843/100000)⟩, ⟨289, true, (704097/1000000)⟩, ⟨249, true, (704097/1000000)⟩, ⟨17, true, (14243/100000)⟩, ⟨457, true, (24631/200000)⟩, ⟨456, true, (105601/500000)⟩, ⟨378, true, (25423/125000)⟩, ⟨368, true, (121049/1000000)⟩, ⟨689, true, (182269/500000)⟩, ⟨16, true, (14243/100000)⟩, ⟨478, true, (105207/1000000)⟩, ⟨468, true, (105207/1000000)⟩, ⟨189, true, (293453/1000000)⟩, ⟨24, true, (36249/125000)⟩, ⟨129, true, (113599/1000000)⟩, ⟨248, true, (53919/500000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨24, false, (311759060479/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 19, 23, 24, 25, 33, 45, 46, 48, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [11, 50, 40], ⟨389, true, (48673/125000)⟩⟩, ⟨.polynomial 47, [10, 48, 45], ⟨145, true, (61831/200000)⟩⟩, ⟨.polynomial 2, [70, 8, 68, 21, 31], ⟨29, true, (116451/1000000)⟩⟩, ⟨.polynomial 4, [60, 3, 10, 59, 34], ⟨269, true, (71279/500000)⟩⟩, ⟨.polynomial 10, [24, 52, 11, 53, 35], ⟨489, true, (54717/500000)⟩⟩, ⟨.polynomial 11, [59, 54, 58, 3, 32], ⟨148, true, (75063/500000)⟩⟩, ⟨.polynomial 14, [10, 55, 68, 59, 31], ⟨48, true, (65139/500000)⟩⟩, ⟨.polynomial 15, [65, 2, 13, 60, 30], ⟨248, true, (109649/1000000)⟩⟩]
def state8 : List Endpoint := [⟨248, true, (109649/1000000)⟩, ⟨48, true, (65139/500000)⟩, ⟨148, true, (75063/500000)⟩, ⟨489, true, (54717/500000)⟩, ⟨269, true, (71279/500000)⟩, ⟨29, true, (116451/1000000)⟩, ⟨145, true, (61831/200000)⟩, ⟨389, true, (48673/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [5, 54, 69, 15, 44], ⟨129, true, (117403/1000000)⟩⟩, ⟨.polynomial 17, [11, 49, 15, 59, 32], ⟨279, true, (1141/8000)⟩⟩, ⟨.polynomial 21, [62, 77, 13, 69, 15, 66, 48], ⟨126, true, (65213/500000)⟩⟩, ⟨.polynomial 22, [27, 8, 71, 18, 4, 7, 39], ⟨46, true, (344/3125)⟩⟩, ⟨.polynomial 23, [59, 18, 27, 3, 6, 2, 42], ⟨178, true, (113441/1000000)⟩⟩, ⟨.polynomial 26, [30, 72, 19, 64, 4, 25, 42], ⟨369, true, (25641/200000)⟩⟩, ⟨.polynomial 28, [32, 56, 21, 77, 11, 23, 50], ⟨257, true, (63987/500000)⟩⟩, ⟨.polynomial 48, [16, 28, 63, 70, 15, 31, 45], ⟨568, true, (43583/200000)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (43583/200000)⟩, ⟨257, true, (63987/500000)⟩, ⟨369, true, (25641/200000)⟩, ⟨178, true, (113441/1000000)⟩, ⟨46, true, (344/3125)⟩, ⟨126, true, (65213/500000)⟩, ⟨279, true, (1141/8000)⟩, ⟨129, true, (117403/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [81, 57, 19, 66, 21, 58, 42], ⟨79, true, (32607/250000)⟩⟩, ⟨.polynomial 30, [84, 5, 74], ⟨24, true, (3701/12500)⟩⟩, ⟨.polynomial 33, [77, 14, 4], ⟨239, true, (363763/1000000)⟩⟩, ⟨.polynomial 35, [75, 74, 3], ⟨258, true, (80783/200000)⟩⟩, ⟨.polynomial 36, [5, 10, 62], ⟨259, true, (363599/1000000)⟩⟩, ⟨.polynomial 38, [8, 62, 61], ⟨189, true, (299441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 79, 10, 89, 26, 80, 75], ⟨368, true, (62463/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 74, 37, 87, 16, 76, 17], ⟨468, true, (53459/500000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (53459/500000)⟩, ⟨368, true, (62463/500000)⟩, ⟨189, true, (299441/1000000)⟩, ⟨259, true, (363599/1000000)⟩, ⟨258, true, (80783/200000)⟩, ⟨239, true, (363763/1000000)⟩, ⟨24, true, (3701/12500)⟩, ⟨79, true, (32607/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 68, 32, 87, 17, 73, 18], ⟨478, true, (53459/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [59, 67, 8, 88, 7, 26, 32], ⟨247, true, (47143/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [60, 68, 9, 89, 93, 82, 22], ⟨267, true, (50153/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [61, 69, 10, 90, 93, 7, 33], ⟨278, true, (367501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 50, 84, 87, 96, 33, 31], ⟨16, true, (38377/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 80, 18, 88, 19, 79, 70], ⟨679, true, (100317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 81, 19, 89, 36, 29, 8], ⟨689, true, (94427/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 41, 87, 88, 38, 10], ⟨269, true, (71953/500000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (71953/500000)⟩, ⟨689, true, (94427/250000)⟩, ⟨679, true, (100317/1000000)⟩, ⟨16, true, (38377/250000)⟩, ⟨278, true, (367501/1000000)⟩, ⟨267, true, (50153/500000)⟩, ⟨247, true, (47143/125000)⟩, ⟨478, true, (53459/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 77, 22, 6, 90, 85, 31], ⟨378, true, (220769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 2, 1, 88, 34, 82, 81], ⟨456, true, (44867/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 74, 24, 6, 35, 83, 82], ⟨457, true, (125337/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 77, 85, 56, 40, 38, 96], ⟨17, true, (38377/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 76, 86, 3, 17, 42], ⟨279, true, (17991/125000)⟩⟩, ⟨.polynomial 39, [10, 7], ⟨249, true, (707473/1000000)⟩⟩, ⟨.polynomial 40, [11, 8], ⟨289, true, (707473/1000000)⟩⟩, ⟨.polynomial 41, [103, 10, 90], ⟨13, true, (84877/250000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (84877/250000)⟩, ⟨289, true, (707473/1000000)⟩, ⟨249, true, (707473/1000000)⟩, ⟨279, true, (17991/125000)⟩, ⟨17, true, (38377/250000)⟩, ⟨457, true, (125337/1000000)⟩, ⟨456, true, (44867/200000)⟩, ⟨378, true, (220769/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨13, true, (84877/250000)⟩, ⟨289, true, (707473/1000000)⟩, ⟨249, true, (707473/1000000)⟩, ⟨279, true, (17991/125000)⟩, ⟨17, true, (38377/250000)⟩, ⟨457, true, (125337/1000000)⟩, ⟨456, true, (44867/200000)⟩, ⟨378, true, (220769/1000000)⟩, ⟨269, true, (71953/500000)⟩, ⟨689, true, (94427/250000)⟩, ⟨16, true, (38377/250000)⟩, ⟨247, true, (47143/125000)⟩, ⟨478, true, (53459/500000)⟩, ⟨468, true, (53459/500000)⟩, ⟨368, true, (62463/500000)⟩, ⟨189, true, (299441/1000000)⟩, ⟨24, true, (3701/12500)⟩, ⟨257, true, (63987/500000)⟩, ⟨369, true, (25641/200000)⟩, ⟨129, true, (117403/1000000)⟩, ⟨248, true, (109649/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 22, 25, 26, 31, 32, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [61, 57, 14], ⟨38, true, (155463/500000)⟩⟩, ⟨.polynomial 43, [61, 5, 44], ⟨15, true, (84877/250000)⟩⟩, ⟨.polynomial 44, [58, 10, 20], ⟨239, true, (365111/1000000)⟩⟩, ⟨.polynomial 0, [57, 56, 9], ⟨245, true, (82067/200000)⟩⟩, ⟨.polynomial 45, [21, 7, 45], ⟨259, true, (182451/500000)⟩⟩, ⟨.polynomial 46, [12, 53, 44], ⟨389, true, (406769/1000000)⟩⟩, ⟨.polynomial 47, [11, 51, 49], ⟨145, true, (311337/1000000)⟩⟩, ⟨.polynomial 2, [72, 8, 70, 26, 36], ⟨29, true, (118099/1000000)⟩⟩]
def state13 : List Endpoint := [⟨29, true, (118099/1000000)⟩, ⟨145, true, (311337/1000000)⟩, ⟨389, true, (406769/1000000)⟩, ⟨259, true, (182451/500000)⟩, ⟨245, true, (82067/200000)⟩, ⟨239, true, (365111/1000000)⟩, ⟨15, true, (84877/250000)⟩, ⟨38, true, (155463/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [62, 3, 10, 61, 39], ⟨269, true, (144537/1000000)⟩⟩, ⟨.polynomial 49, [63, 10, 29, 0, 39], ⟨268, true, (46661/500000)⟩⟩, ⟨.polynomial 10, [30, 56, 12, 57, 41], ⟨489, true, (110133/1000000)⟩⟩, ⟨.polynomial 11, [63, 58, 62, 4, 38], ⟨148, true, (150561/1000000)⟩⟩, ⟨.polynomial 14, [11, 59, 71, 63, 37], ⟨48, true, (131051/1000000)⟩⟩, ⟨.polynomial 15, [68, 2, 14, 64, 36], ⟨248, true, (110199/1000000)⟩⟩, ⟨.polynomial 16, [6, 58, 72, 16, 50], ⟨129, true, (118331/1000000)⟩⟩, ⟨.polynomial 17, [12, 54, 16, 63, 38], ⟨279, true, (28913/200000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (28913/200000)⟩, ⟨129, true, (118331/1000000)⟩, ⟨248, true, (110199/1000000)⟩, ⟨48, true, (131051/1000000)⟩, ⟨148, true, (150561/1000000)⟩, ⟨489, true, (110133/1000000)⟩, ⟨268, true, (46661/500000)⟩, ⟨269, true, (144537/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [18, 55, 0, 5, 44], ⟨479, true, (18681/200000)⟩⟩, ⟨.polynomial 21, [67, 81, 15, 73, 17, 70, 55], ⟨126, true, (132853/1000000)⟩⟩, ⟨.polynomial 22, [31, 10, 75, 20, 5, 9, 46], ⟨46, true, (111291/1000000)⟩⟩, ⟨.polynomial 23, [64, 20, 31, 4, 7, 3, 49], ⟨178, true, (114547/1000000)⟩⟩, ⟨.polynomial 26, [35, 76, 21, 69, 5, 34, 49], ⟨369, true, (129933/1000000)⟩⟩, ⟨.polynomial 51, [76, 4, 15, 32, 18, 33, 49], ⟨347, true, (45981/200000)⟩⟩, ⟨.polynomial 28, [38, 63, 24, 82, 14, 27, 58], ⟨257, true, (129581/1000000)⟩⟩, ⟨.polynomial 48, [19, 32, 69, 13, 18, 36, 53], ⟨568, true, (231673/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (231673/1000000)⟩, ⟨257, true, (129581/1000000)⟩, ⟨347, true, (45981/200000)⟩, ⟨369, true, (129933/1000000)⟩, ⟨178, true, (114547/1000000)⟩, ⟨46, true, (111291/1000000)⟩, ⟨126, true, (132853/1000000)⟩, ⟨479, true, (18681/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [86, 64, 22, 72, 24, 65, 50], ⟨79, true, (16607/125000)⟩⟩, ⟨.polynomial 30, [89, 6, 79], ⟨24, true, (297291/1000000)⟩⟩, ⟨.polynomial 52, [90, 83, 16], ⟨28, true, (139661/500000)⟩⟩, ⟨.polynomial 33, [83, 18, 6], ⟨239, true, (36747/100000)⟩⟩, ⟨.polynomial 35, [81, 18, 4], ⟨258, true, (83599/200000)⟩⟩, ⟨.polynomial 36, [6, 13, 70], ⟨259, true, (183573/500000)⟩⟩, ⟨.polynomial 53, [8, 78, 13], ⟨349, true, (41631/100000)⟩⟩, ⟨.polynomial 54, [76, 14, 71], ⟨149, true, (55881/200000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (55881/200000)⟩, ⟨349, true, (41631/100000)⟩, ⟨259, true, (183573/500000)⟩, ⟨258, true, (83599/200000)⟩, ⟨239, true, (36747/100000)⟩, ⟨28, true, (139661/500000)⟩, ⟨24, true, (297291/1000000)⟩, ⟨79, true, (16607/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [12, 72, 71], ⟨189, true, (300547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 82, 43, 94, 20, 84, 21], ⟨468, true, (13387/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 77, 38, 94, 21, 81, 22], ⟨478, true, (13387/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 76, 10, 95, 9, 31, 37], ⟨247, true, (190787/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 77, 11, 96, 100, 89, 27], ⟨267, true, (50299/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [71, 78, 12, 97, 10, 8, 38], ⟨278, true, (92913/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 60, 91, 94, 103, 38, 36], ⟨16, true, (31271/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 88, 21, 95, 41, 8, 7], ⟨469, true, (185681/500000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (185681/500000)⟩, ⟨16, true, (31271/200000)⟩, ⟨278, true, (92913/250000)⟩, ⟨267, true, (50299/500000)⟩, ⟨247, true, (190787/500000)⟩, ⟨478, true, (13387/125000)⟩, ⟨468, true, (13387/125000)⟩, ⟨189, true, (300547/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨469, true, (185681/500000)⟩, ⟨16, true, (31271/200000)⟩, ⟨278, true, (92913/250000)⟩, ⟨267, true, (50299/500000)⟩, ⟨247, true, (190787/500000)⟩, ⟨478, true, (13387/125000)⟩, ⟨468, true, (13387/125000)⟩, ⟨189, true, (300547/1000000)⟩, ⟨149, true, (55881/200000)⟩, ⟨259, true, (183573/500000)⟩, ⟨239, true, (36747/100000)⟩, ⟨24, true, (297291/1000000)⟩, ⟨257, true, (129581/1000000)⟩, ⟨369, true, (129933/1000000)⟩, ⟨126, true, (132853/1000000)⟩, ⟨479, true, (18681/200000)⟩, ⟨279, true, (28913/200000)⟩, ⟨129, true, (118331/1000000)⟩, ⟨248, true, (110199/1000000)⟩, ⟨389, true, (406769/1000000)⟩, ⟨245, true, (82067/200000)⟩, ⟨15, true, (84877/250000)⟩, ⟨13, true, (84877/250000)⟩, ⟨289, true, (707473/1000000)⟩, ⟨249, true, (707473/1000000)⟩, ⟨456, true, (44867/200000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 17, 19, 22, 23, 24, 25, 26, 34, 36, 38, 40, 41, 42, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [37, 53, 14, 60, 16, 52, 45], ⟨679, true, (100603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [38, 54, 15, 61, 24, 20, 8], ⟨689, true, (95731/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [38, 27, 59, 60, 26, 11], ⟨269, true, (144839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [38, 3, 0, 61, 21, 26], ⟨268, true, (93451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [39, 4, 1, 62, 63, 59, 23], ⟨368, true, (63177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [40, 20, 21, 9, 64, 60, 24], ⟨378, true, (57463/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [39, 4, 3, 2, 26, 57, 56], ⟨456, true, (231897/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [40, 51, 23, 9, 27, 58, 57], ⟨457, true, (126733/1000000)⟩⟩]
def state18 : List Endpoint := [⟨457, true, (126733/1000000)⟩, ⟨456, true, (231897/1000000)⟩, ⟨378, true, (57463/250000)⟩, ⟨368, true, (63177/500000)⟩, ⟨268, true, (93451/1000000)⟩, ⟨269, true, (144839/1000000)⟩, ⟨689, true, (95731/250000)⟩, ⟨679, true, (100603/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 54, 60, 34, 30, 29, 70], ⟨17, true, (31271/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [37, 53, 61, 3, 19, 32], ⟨279, true, (144883/1000000)⟩⟩, ⟨.polynomial 39, [13, 9], ⟨249, true, (708051/1000000)⟩⟩, ⟨.polynomial 40, [14, 10], ⟨289, true, (708051/1000000)⟩⟩, ⟨.polynomial 55, [79, 73, 8], ⟨28, true, (279451/1000000)⟩⟩, ⟨.polynomial 41, [78, 14, 66], ⟨13, true, (68471/200000)⟩⟩, ⟨.polynomial 42, [79, 75, 9], ⟨38, true, (156177/500000)⟩⟩, ⟨.polynomial 43, [79, 6, 63], ⟨15, true, (68471/200000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (68471/200000)⟩, ⟨38, true, (156177/500000)⟩, ⟨13, true, (68471/200000)⟩, ⟨28, true, (279451/1000000)⟩, ⟨289, true, (708051/1000000)⟩, ⟨249, true, (708051/1000000)⟩, ⟨279, true, (144883/1000000)⟩, ⟨17, true, (31271/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [76, 13, 29], ⟨239, true, (91943/250000)⟩⟩, ⟨.polynomial 0, [75, 74, 10], ⟨245, true, (417897/1000000)⟩⟩, ⟨.polynomial 45, [30, 8, 64], ⟨259, true, (45933/125000)⟩⟩, ⟨.polynomial 46, [13, 71, 63], ⟨389, true, (103963/250000)⟩⟩, ⟨.polynomial 47, [12, 69, 68], ⟨145, true, (312733/1000000)⟩⟩, ⟨.polynomial 2, [89, 9, 8, 38, 55], ⟨29, true, (118537/1000000)⟩⟩, ⟨.polynomial 4, [80, 3, 11, 79, 58], ⟨269, true, (453/3125)⟩⟩, ⟨.polynomial 49, [81, 11, 41, 0, 58], ⟨268, true, (93527/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (93527/1000000)⟩, ⟨269, true, (453/3125)⟩, ⟨29, true, (118537/1000000)⟩, ⟨145, true, (312733/1000000)⟩, ⟨389, true, (103963/250000)⟩, ⟨259, true, (45933/125000)⟩, ⟨245, true, (417897/1000000)⟩, ⟨239, true, (91943/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [42, 74, 13, 75, 60], ⟨489, true, (22057/200000)⟩⟩, ⟨.polynomial 11, [81, 76, 80, 4, 57], ⟨148, true, (150839/1000000)⟩⟩, ⟨.polynomial 14, [11, 77, 89, 81, 56], ⟨48, true, (16417/125000)⟩⟩, ⟨.polynomial 15, [86, 2, 15, 82, 55], ⟨248, true, (110297/1000000)⟩⟩, ⟨.polynomial 16, [6, 36, 90, 17, 69], ⟨129, true, (118599/1000000)⟩⟩, ⟨.polynomial 17, [12, 73, 17, 81, 57], ⟨279, true, (72501/500000)⟩⟩, ⟨.polynomial 50, [19, 74, 0, 5, 63], ⟨479, true, (93547/1000000)⟩⟩, ⟨.polynomial 21, [85, 98, 15, 91, 17, 88, 74], ⟨126, true, (133477/1000000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (133477/1000000)⟩, ⟨479, true, (93547/1000000)⟩, ⟨279, true, (72501/500000)⟩, ⟨129, true, (118599/1000000)⟩, ⟨248, true, (110297/1000000)⟩, ⟨48, true, (16417/125000)⟩, ⟨148, true, (150839/1000000)⟩, ⟨489, true, (22057/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [38, 10, 93, 21, 5, 9, 65], ⟨46, true, (5577/50000)⟩⟩, ⟨.polynomial 23, [82, 21, 38, 4, 7, 3, 68], ⟨178, true, (114787/1000000)⟩⟩, ⟨.polynomial 26, [41, 94, 22, 87, 5, 29, 68], ⟨369, true, (130363/1000000)⟩⟩, ⟨.polynomial 51, [94, 4, 15, 39, 18, 40, 68], ⟨347, true, (118171/500000)⟩⟩, ⟨.polynomial 28, [47, 82, 25, 100, 14, 28, 77], ⟨257, true, (32511/250000)⟩⟩, ⟨.polynomial 48, [19, 35, 87, 13, 18, 43, 72], ⟨568, true, (237839/1000000)⟩⟩, ⟨.polynomial 29, [104, 83, 22, 90, 24, 84, 69], ⟨79, true, (133479/1000000)⟩⟩, ⟨.polynomial 30, [106, 6, 97], ⟨24, true, (14877/50000)⟩⟩]
def state22 : List Endpoint := [⟨24, true, (14877/50000)⟩, ⟨79, true, (133479/1000000)⟩, ⟨568, true, (237839/1000000)⟩, ⟨257, true, (32511/250000)⟩, ⟨347, true, (118171/500000)⟩, ⟨369, true, (130363/1000000)⟩, ⟨178, true, (114787/1000000)⟩, ⟨46, true, (5577/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨24, true, (14877/50000)⟩, ⟨79, true, (133479/1000000)⟩, ⟨568, true, (237839/1000000)⟩, ⟨257, true, (32511/250000)⟩, ⟨347, true, (118171/500000)⟩, ⟨369, true, (130363/1000000)⟩, ⟨178, true, (114787/1000000)⟩, ⟨126, true, (133477/1000000)⟩, ⟨479, true, (93547/1000000)⟩, ⟨279, true, (72501/500000)⟩, ⟨129, true, (118599/1000000)⟩, ⟨248, true, (110297/1000000)⟩, ⟨48, true, (16417/125000)⟩, ⟨148, true, (150839/1000000)⟩, ⟨268, true, (93527/1000000)⟩, ⟨269, true, (453/3125)⟩, ⟨389, true, (103963/250000)⟩, ⟨245, true, (417897/1000000)⟩, ⟨15, true, (68471/200000)⟩, ⟨13, true, (68471/200000)⟩, ⟨289, true, (708051/1000000)⟩, ⟨249, true, (708051/1000000)⟩, ⟨17, true, (31271/200000)⟩, ⟨456, true, (231897/1000000)⟩, ⟨16, true, (31271/200000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 24, 26, 28, 29, 31, 33, 41, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 52, [66, 60, 14], ⟨28, true, (279527/1000000)⟩⟩, ⟨.polynomial 33, [60, 16, 6], ⟨239, true, (368323/1000000)⟩⟩, ⟨.polynomial 35, [58, 16, 4], ⟨258, true, (212183/500000)⟩⟩, ⟨.polynomial 36, [6, 12, 48], ⟨259, true, (184023/500000)⟩⟩, ⟨.polynomial 53, [8, 55, 12], ⟨349, true, (422889/1000000)⟩⟩, ⟨.polynomial 54, [53, 13, 49], ⟨149, true, (279547/1000000)⟩⟩, ⟨.polynomial 38, [12, 50, 49], ⟨189, true, (300787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 59, 31, 71, 19, 61, 20], ⟨468, true, (107179/1000000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (107179/1000000)⟩, ⟨189, true, (300787/1000000)⟩, ⟨149, true, (279547/1000000)⟩, ⟨349, true, (422889/1000000)⟩, ⟨259, true, (184023/500000)⟩, ⟨258, true, (212183/500000)⟩, ⟨239, true, (368323/1000000)⟩, ⟨28, true, (279527/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [47, 55, 30, 71, 20, 58, 21], ⟨478, true, (107179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [47, 54, 10, 72, 9, 26, 30], ⟨247, true, (383531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 55, 11, 73, 76, 66, 25], ⟨267, true, (5033/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [49, 56, 12, 74, 10, 8, 31], ⟨278, true, (186677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [49, 38, 68, 71, 79, 31, 30], ⟨16, true, (157087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 65, 20, 72, 34, 8, 7], ⟨469, true, (186533/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 66, 21, 73, 23, 65, 58], ⟨679, true, (100667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 67, 22, 74, 35, 31, 8], ⟨689, true, (38519/100000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (38519/100000)⟩, ⟨679, true, (100667/1000000)⟩, ⟨469, true, (186533/500000)⟩, ⟨16, true, (157087/1000000)⟩, ⟨278, true, (186677/500000)⟩, ⟨267, true, (5033/50000)⟩, ⟨247, true, (383531/1000000)⟩, ⟨478, true, (107179/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 39, 72, 73, 37, 12], ⟨269, true, (145039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [51, 3, 0, 74, 28, 37], ⟨268, true, (46777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 4, 1, 75, 76, 72, 34], ⟨368, true, (3183/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 27, 28, 9, 77, 73, 35], ⟨378, true, (29317/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 4, 3, 2, 37, 70, 69], ⟨456, true, (236049/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 64, 30, 9, 38, 71, 70], ⟨457, true, (127537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 67, 73, 47, 41, 40, 83], ⟨17, true, (157087/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [50, 66, 74, 3, 21, 43], ⟨279, true, (36269/250000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (36269/250000)⟩, ⟨17, true, (157087/1000000)⟩, ⟨457, true, (127537/1000000)⟩, ⟨456, true, (236049/1000000)⟩, ⟨378, true, (29317/125000)⟩, ⟨368, true, (3183/25000)⟩, ⟨268, true, (46777/500000)⟩, ⟨269, true, (145039/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [13, 9], ⟨249, true, (708177/1000000)⟩⟩, ⟨.polynomial 40, [14, 10], ⟨289, true, (708177/1000000)⟩⟩, ⟨.polynomial 55, [92, 86, 8], ⟨28, true, (139777/500000)⟩⟩, ⟨.polynomial 41, [91, 14, 79], ⟨13, true, (343087/1000000)⟩⟩, ⟨.polynomial 42, [92, 88, 9], ⟨38, true, (7833/25000)⟩⟩, ⟨.polynomial 43, [92, 6, 76], ⟨15, true, (343087/1000000)⟩⟩, ⟨.polynomial 44, [89, 13, 35], ⟨239, true, (184201/500000)⟩⟩, ⟨.polynomial 0, [88, 87, 10], ⟨245, true, (422049/1000000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (422049/1000000)⟩, ⟨239, true, (184201/500000)⟩, ⟨15, true, (343087/1000000)⟩, ⟨38, true, (7833/25000)⟩, ⟨13, true, (343087/1000000)⟩, ⟨28, true, (139777/500000)⟩, ⟨289, true, (708177/1000000)⟩, ⟨249, true, (708177/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [35, 8, 77], ⟨259, true, (9203/25000)⟩⟩, ⟨.polynomial 46, [13, 84, 76], ⟨389, true, (52567/125000)⟩⟩, ⟨.polynomial 47, [12, 82, 81], ⟨145, true, (313537/1000000)⟩⟩, ⟨.polynomial 2, [102, 9, 8, 45, 68], ⟨29, true, (1854/15625)⟩⟩, ⟨.polynomial 4, [93, 3, 11, 92, 71], ⟨269, true, (72533/500000)⟩⟩, ⟨.polynomial 49, [94, 11, 48, 0, 71], ⟨268, true, (9357/100000)⟩⟩, ⟨.polynomial 10, [49, 87, 13, 88, 73], ⟨489, true, (27579/250000)⟩⟩, ⟨.polynomial 11, [94, 89, 93, 4, 70], ⟨148, true, (151/1000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (151/1000)⟩, ⟨489, true, (27579/250000)⟩, ⟨268, true, (9357/100000)⟩, ⟨269, true, (72533/500000)⟩, ⟨29, true, (1854/15625)⟩, ⟨145, true, (313537/1000000)⟩, ⟨389, true, (52567/125000)⟩, ⟨259, true, (9203/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨148, true, (151/1000)⟩, ⟨489, true, (27579/250000)⟩, ⟨268, true, (9357/100000)⟩, ⟨269, true, (72533/500000)⟩, ⟨29, true, (1854/15625)⟩, ⟨145, true, (313537/1000000)⟩, ⟨389, true, (52567/125000)⟩, ⟨259, true, (9203/25000)⟩, ⟨245, true, (422049/1000000)⟩, ⟨239, true, (184201/500000)⟩, ⟨15, true, (343087/1000000)⟩, ⟨38, true, (7833/25000)⟩, ⟨13, true, (343087/1000000)⟩, ⟨289, true, (708177/1000000)⟩, ⟨249, true, (708177/1000000)⟩, ⟨17, true, (157087/1000000)⟩, ⟨457, true, (127537/1000000)⟩, ⟨456, true, (236049/1000000)⟩, ⟨368, true, (3183/25000)⟩, ⟨689, true, (38519/100000)⟩, ⟨16, true, (157087/1000000)⟩, ⟨247, true, (383531/1000000)⟩, ⟨478, true, (107179/1000000)⟩, ⟨468, true, (107179/1000000)⟩, ⟨189, true, (300787/1000000)⟩, ⟨149, true, (279547/1000000)⟩, ⟨24, true, (14877/50000)⟩, ⟨369, true, (130363/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33350542643/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 24, 27, 30, 31, 32, 33, 34, 40, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [11, 53, 65, 57, 32], ⟨48, true, (16441/125000)⟩⟩, ⟨.polynomial 15, [62, 2, 14, 58, 31], ⟨248, true, (55159/500000)⟩⟩, ⟨.polynomial 16, [6, 27, 66, 16, 45], ⟨129, true, (118673/1000000)⟩⟩, ⟨.polynomial 17, [12, 49, 16, 57, 33], ⟨279, true, (9069/62500)⟩⟩, ⟨.polynomial 50, [18, 50, 0, 5, 39], ⟨479, true, (46789/500000)⟩⟩, ⟨.polynomial 21, [61, 74, 15, 67, 17, 64, 50], ⟨126, true, (133637/1000000)⟩⟩, ⟨.polynomial 22, [29, 10, 69, 20, 5, 9, 41], ⟨46, true, (111627/1000000)⟩⟩, ⟨.polynomial 23, [58, 20, 29, 4, 7, 3, 44], ⟨178, true, (22973/200000)⟩⟩]
def state28 : List Endpoint := [⟨178, true, (22973/200000)⟩, ⟨46, true, (111627/1000000)⟩, ⟨126, true, (133637/1000000)⟩, ⟨479, true, (46789/500000)⟩, ⟨279, true, (9069/62500)⟩, ⟨129, true, (118673/1000000)⟩, ⟨248, true, (55159/500000)⟩, ⟨48, true, (16441/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [6, 35, 9, 70, 22, 26, 43], ⟨346, true, (32807/250000)⟩⟩, ⟨.polynomial 26, [33, 71, 22, 64, 6, 27, 45], ⟨369, true, (130553/1000000)⟩⟩, ⟨.polynomial 51, [71, 5, 16, 31, 19, 32, 45], ⟨347, true, (239441/1000000)⟩⟩, ⟨.polynomial 28, [37, 59, 25, 77, 15, 27, 54], ⟨257, true, (65109/500000)⟩⟩, ⟨.polynomial 48, [20, 31, 64, 14, 19, 35, 49], ⟨568, true, (240869/1000000)⟩⟩, ⟨.polynomial 29, [81, 60, 23, 67, 25, 61, 46], ⟨79, true, (3341/25000)⟩⟩, ⟨.polynomial 30, [83, 7, 74], ⟨24, true, (297627/1000000)⟩⟩, ⟨.polynomial 52, [84, 78, 17], ⟨28, true, (27957/100000)⟩⟩]
def state29 : List Endpoint := [⟨28, true, (27957/100000)⟩, ⟨24, true, (297627/1000000)⟩, ⟨79, true, (3341/25000)⟩, ⟨568, true, (240869/1000000)⟩, ⟨257, true, (65109/500000)⟩, ⟨347, true, (239441/1000000)⟩, ⟨369, true, (130553/1000000)⟩, ⟨346, true, (32807/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [83, 9, 7], ⟨34, true, (67171/200000)⟩⟩, ⟨.polynomial 33, [79, 20, 7], ⟨239, true, (368619/1000000)⟩⟩, ⟨.polynomial 35, [77, 20, 5], ⟨258, true, (427439/1000000)⟩⟩, ⟨.polynomial 36, [7, 15, 67], ⟨259, true, (184161/500000)⟩⟩, ⟨.polynomial 53, [9, 74, 15], ⟨349, true, (426019/1000000)⟩⟩, ⟨.polynomial 54, [72, 16, 68], ⟨149, true, (139789/500000)⟩⟩, ⟨.polynomial 38, [14, 69, 68], ⟨189, true, (60173/200000)⟩⟩, ⟨.polynomial 58, [28], ⟨134, false, (686463/1000000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (686463/1000000)⟩, ⟨189, true, (60173/200000)⟩, ⟨149, true, (139789/500000)⟩, ⟨349, true, (426019/1000000)⟩, ⟨259, true, (184161/500000)⟩, ⟨258, true, (427439/1000000)⟩, ⟨239, true, (368619/1000000)⟩, ⟨34, true, (67171/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 79, 44, 91, 23, 81, 24], ⟨468, true, (107231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 75, 40, 91, 24, 78, 25], ⟨478, true, (107231/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 74, 12, 92, 11, 34, 40], ⟨247, true, (76903/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 75, 13, 93, 96, 86, 30], ⟨267, true, (25169/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [69, 76, 14, 94, 12, 9, 41], ⟨278, true, (46761/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 58, 88, 91, 99, 41, 39], ⟨16, true, (6291/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 85, 24, 92, 44, 9, 8], ⟨469, true, (74761/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 86, 25, 93, 27, 85, 78], ⟨679, true, (50341/500000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (50341/500000)⟩, ⟨469, true, (74761/200000)⟩, ⟨16, true, (6291/40000)⟩, ⟨278, true, (46761/125000)⟩, ⟨267, true, (25169/250000)⟩, ⟨247, true, (76903/200000)⟩, ⟨478, true, (107231/1000000)⟩, ⟨468, true, (107231/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨679, true, (50341/500000)⟩, ⟨469, true, (74761/200000)⟩, ⟨16, true, (6291/40000)⟩, ⟨278, true, (46761/125000)⟩, ⟨267, true, (25169/250000)⟩, ⟨247, true, (76903/200000)⟩, ⟨478, true, (107231/1000000)⟩, ⟨468, true, (107231/1000000)⟩, ⟨134, false, (686463/1000000)⟩, ⟨189, true, (60173/200000)⟩, ⟨149, true, (139789/500000)⟩, ⟨259, true, (184161/500000)⟩, ⟨239, true, (368619/1000000)⟩, ⟨34, true, (67171/200000)⟩, ⟨24, true, (297627/1000000)⟩, ⟨257, true, (65109/500000)⟩, ⟨369, true, (130553/1000000)⟩, ⟨126, true, (133637/1000000)⟩, ⟨479, true, (46789/500000)⟩, ⟨279, true, (9069/62500)⟩, ⟨129, true, (118673/1000000)⟩, ⟨248, true, (55159/500000)⟩, ⟨389, true, (52567/125000)⟩, ⟨245, true, (422049/1000000)⟩, ⟨15, true, (343087/1000000)⟩, ⟨13, true, (343087/1000000)⟩, ⟨289, true, (708177/1000000)⟩, ⟨249, true, (708177/1000000)⟩, ⟨456, true, (236049/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 20, 22, 26, 27, 28, 29, 30, 38, 40, 42, 44, 45, 46, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [40, 56, 17, 63, 26, 22, 9], ⟨689, true, (386281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [40, 29, 61, 62, 28, 12], ⟨269, true, (145093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [40, 3, 0, 63, 23, 28], ⟨268, true, (93577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [41, 4, 1, 64, 65, 61, 25], ⟨368, true, (63909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [42, 22, 23, 9, 66, 62, 26], ⟨378, true, (118479/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 4, 3, 2, 28, 59, 58], ⟨456, true, (238287/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 53, 25, 9, 29, 60, 59], ⟨457, true, (127979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 56, 62, 36, 32, 31, 72], ⟨17, true, (6291/40000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (6291/40000)⟩, ⟨457, true, (127979/1000000)⟩, ⟨456, true, (238287/1000000)⟩, ⟨378, true, (118479/500000)⟩, ⟨368, true, (63909/500000)⟩, ⟨268, true, (93577/1000000)⟩, ⟨269, true, (145093/1000000)⟩, ⟨689, true, (386281/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [39, 55, 63, 3, 20, 34], ⟨279, true, (145133/1000000)⟩⟩, ⟨.polynomial 39, [13, 9], ⟨249, true, (44263/62500)⟩⟩, ⟨.polynomial 40, [14, 10], ⟨289, true, (44263/62500)⟩⟩, ⟨.polynomial 55, [80, 75, 8], ⟨28, true, (279577/1000000)⟩⟩, ⟨.polynomial 41, [80, 14, 68], ⟨13, true, (13731/40000)⟩⟩, ⟨.polynomial 42, [81, 77, 9], ⟨38, true, (156909/500000)⟩⟩, ⟨.polynomial 43, [81, 6, 65], ⟨15, true, (13731/40000)⟩⟩, ⟨.polynomial 44, [78, 13, 31], ⟨239, true, (184323/500000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (184323/500000)⟩, ⟨15, true, (13731/40000)⟩, ⟨38, true, (156909/500000)⟩, ⟨13, true, (13731/40000)⟩, ⟨28, true, (279577/1000000)⟩, ⟨289, true, (44263/62500)⟩, ⟨249, true, (44263/62500)⟩, ⟨279, true, (145133/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [77, 76, 10], ⟨245, true, (424287/1000000)⟩⟩, ⟨.polynomial 45, [32, 8, 66], ⟨259, true, (368351/1000000)⟩⟩, ⟨.polynomial 46, [13, 73, 65], ⟨389, true, (211479/500000)⟩⟩, ⟨.polynomial 47, [12, 71, 70], ⟨145, true, (313979/1000000)⟩⟩, ⟨.polynomial 2, [90, 9, 8, 40, 57], ⟨29, true, (118687/1000000)⟩⟩, ⟨.polynomial 4, [82, 3, 11, 81, 60], ⟨269, true, (145101/1000000)⟩⟩, ⟨.polynomial 49, [83, 11, 43, 0, 60], ⟨268, true, (46791/500000)⟩⟩, ⟨.polynomial 10, [44, 76, 13, 77, 62], ⟨489, true, (110323/1000000)⟩⟩]
def state34 : List Endpoint := [⟨489, true, (110323/1000000)⟩, ⟨268, true, (46791/500000)⟩, ⟨269, true, (145101/1000000)⟩, ⟨29, true, (118687/1000000)⟩, ⟨145, true, (313979/1000000)⟩, ⟨389, true, (211479/500000)⟩, ⟨259, true, (368351/1000000)⟩, ⟨245, true, (424287/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [83, 78, 82, 4, 59], ⟨148, true, (9443/62500)⟩⟩, ⟨.polynomial 59, [12, 5, 10, 84, 59], ⟨14, true, (306429/1000000)⟩⟩, ⟨.polynomial 14, [12, 80, 92, 84, 59], ⟨48, true, (32907/250000)⟩⟩, ⟨.polynomial 15, [89, 3, 16, 85, 58], ⟨248, true, (110323/1000000)⟩⟩, ⟨.polynomial 16, [7, 38, 93, 18, 72], ⟨129, true, (118691/1000000)⟩⟩, ⟨.polynomial 17, [13, 76, 18, 84, 60], ⟨279, true, (145141/1000000)⟩⟩, ⟨.polynomial 50, [20, 77, 0, 6, 66], ⟨479, true, (93587/1000000)⟩⟩, ⟨.polynomial 21, [88, 100, 16, 94, 18, 91, 77], ⟨126, true, (66839/500000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (66839/500000)⟩, ⟨479, true, (93587/1000000)⟩, ⟨279, true, (145141/1000000)⟩, ⟨129, true, (118691/1000000)⟩, ⟨248, true, (110323/1000000)⟩, ⟨48, true, (32907/250000)⟩, ⟨14, true, (306429/1000000)⟩, ⟨148, true, (9443/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 22, [39, 11, 96, 22, 5, 10, 68], ⟨46, true, (111663/1000000)⟩⟩, ⟨.polynomial 23, [85, 22, 39, 4, 8, 3, 71], ⟨178, true, (57449/500000)⟩⟩, ⟨.polynomial 56, [6, 50, 10, 97, 24, 30, 70], ⟨346, true, (131661/1000000)⟩⟩, ⟨.polynomial 26, [44, 98, 24, 91, 6, 31, 72], ⟨369, true, (130639/1000000)⟩⟩, ⟨.polynomial 51, [98, 5, 17, 41, 20, 42, 72], ⟨347, true, (241031/1000000)⟩⟩, ⟨.polynomial 28, [51, 86, 27, 104, 16, 30, 81], ⟨257, true, (130299/1000000)⟩⟩, ⟨.polynomial 48, [21, 37, 91, 15, 20, 45, 76], ⟨568, true, (48487/200000)⟩⟩, ⟨.polynomial 60, [52, 87, 13, 94, 26, 8, 47], ⟨79, true, (66907/500000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (66907/500000)⟩, ⟨568, true, (48487/200000)⟩, ⟨257, true, (130299/1000000)⟩, ⟨347, true, (241031/1000000)⟩, ⟨369, true, (130639/1000000)⟩, ⟨346, true, (131661/1000000)⟩, ⟨178, true, (57449/500000)⟩, ⟨46, true, (111663/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (66907/500000)⟩, ⟨568, true, (48487/200000)⟩, ⟨257, true, (130299/1000000)⟩, ⟨347, true, (241031/1000000)⟩, ⟨369, true, (130639/1000000)⟩, ⟨346, true, (131661/1000000)⟩, ⟨178, true, (57449/500000)⟩, ⟨46, true, (111663/1000000)⟩, ⟨126, true, (66839/500000)⟩, ⟨479, true, (93587/1000000)⟩, ⟨279, true, (145141/1000000)⟩, ⟨129, true, (118691/1000000)⟩, ⟨248, true, (110323/1000000)⟩, ⟨48, true, (32907/250000)⟩, ⟨148, true, (9443/62500)⟩, ⟨268, true, (46791/500000)⟩, ⟨269, true, (145101/1000000)⟩, ⟨145, true, (313979/1000000)⟩, ⟨389, true, (211479/500000)⟩, ⟨245, true, (424287/1000000)⟩, ⟨15, true, (13731/40000)⟩, ⟨13, true, (13731/40000)⟩, ⟨289, true, (44263/62500)⟩, ⟨249, true, (44263/62500)⟩, ⟨17, true, (6291/40000)⟩, ⟨456, true, (238287/1000000)⟩, ⟨16, true, (6291/40000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 25, 27, 29, 30, 32, 34, 42, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [67, 7, 59], ⟨24, true, (297663/1000000)⟩⟩, ⟨.polynomial 52, [68, 63, 16], ⟨28, true, (139791/500000)⟩⟩, ⟨.polynomial 57, [68, 9, 7], ⟨34, true, (84081/250000)⟩⟩, ⟨.polynomial 33, [64, 19, 7], ⟨239, true, (18437/50000)⟩⟩, ⟨.polynomial 35, [62, 19, 5], ⟨258, true, (429017/1000000)⟩⟩, ⟨.polynomial 36, [7, 15, 52], ⟨259, true, (9211/25000)⟩⟩, ⟨.polynomial 53, [9, 59, 15], ⟨349, true, (213809/500000)⟩⟩, ⟨.polynomial 54, [57, 16, 53], ⟨149, true, (279587/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (279587/1000000)⟩, ⟨349, true, (213809/500000)⟩, ⟨259, true, (9211/25000)⟩, ⟨258, true, (429017/1000000)⟩, ⟨239, true, (18437/50000)⟩, ⟨34, true, (84081/250000)⟩, ⟨28, true, (139791/500000)⟩, ⟨24, true, (297663/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [14, 54, 53], ⟨189, true, (150449/500000)⟩⟩, ⟨.polynomial 58, [26], ⟨134, false, (686021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 64, 36, 76, 23, 66, 24], ⟨468, true, (53629/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [52, 60, 35, 76, 24, 63, 25], ⟨478, true, (53629/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [52, 59, 12, 77, 11, 31, 35], ⟨247, true, (96263/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 60, 13, 78, 80, 71, 29], ⟨267, true, (100681/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [54, 61, 14, 79, 12, 9, 36], ⟨278, true, (93619/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [54, 43, 73, 76, 83, 36, 35], ⟨16, true, (157323/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (157323/1000000)⟩, ⟨278, true, (93619/250000)⟩, ⟨267, true, (100681/1000000)⟩, ⟨247, true, (96263/250000)⟩, ⟨478, true, (53629/500000)⟩, ⟨468, true, (53629/500000)⟩, ⟨134, false, (686021/1000000)⟩, ⟨189, true, (150449/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [54, 70, 24, 77, 39, 9, 8], ⟨469, true, (374163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 71, 25, 78, 27, 70, 63], ⟨679, true, (6293/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 72, 26, 79, 40, 36, 9], ⟨689, true, (386827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [56, 44, 77, 78, 42, 13], ⟨269, true, (145113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [56, 3, 0, 79, 32, 42], ⟨268, true, (5849/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 4, 1, 80, 81, 77, 39], ⟨368, true, (5123/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 31, 32, 9, 82, 78, 40], ⟨378, true, (9529/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 4, 3, 2, 42, 75, 74], ⟨456, true, (119741/500000)⟩⟩]
def state39 : List Endpoint := [⟨456, true, (119741/500000)⟩, ⟨378, true, (9529/40000)⟩, ⟨368, true, (5123/40000)⟩, ⟨268, true, (5849/62500)⟩, ⟨269, true, (145113/1000000)⟩, ⟨689, true, (386827/1000000)⟩, ⟨679, true, (6293/62500)⟩, ⟨469, true, (374163/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [58, 69, 34, 9, 43, 76, 75], ⟨457, true, (16027/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 72, 78, 52, 46, 45, 88], ⟨17, true, (157323/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 71, 79, 3, 22, 48], ⟨279, true, (145153/1000000)⟩⟩, ⟨.polynomial 39, [13, 9], ⟨249, true, (708219/1000000)⟩⟩, ⟨.polynomial 40, [14, 10], ⟨289, true, (708219/1000000)⟩⟩, ⟨.polynomial 55, [96, 91, 8], ⟨28, true, (8737/31250)⟩⟩, ⟨.polynomial 41, [96, 14, 84], ⟨13, true, (343323/1000000)⟩⟩, ⟨.polynomial 42, [97, 93, 9], ⟨38, true, (12563/40000)⟩⟩]
def state40 : List Endpoint := [⟨38, true, (12563/40000)⟩, ⟨13, true, (343323/1000000)⟩, ⟨28, true, (8737/31250)⟩, ⟨289, true, (708219/1000000)⟩, ⟨249, true, (708219/1000000)⟩, ⟨279, true, (145153/1000000)⟩, ⟨17, true, (157323/1000000)⟩, ⟨457, true, (16027/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨38, true, (12563/40000)⟩, ⟨13, true, (343323/1000000)⟩, ⟨28, true, (8737/31250)⟩, ⟨289, true, (708219/1000000)⟩, ⟨249, true, (708219/1000000)⟩, ⟨279, true, (145153/1000000)⟩, ⟨17, true, (157323/1000000)⟩, ⟨457, true, (16027/125000)⟩, ⟨456, true, (119741/500000)⟩, ⟨378, true, (9529/40000)⟩, ⟨368, true, (5123/40000)⟩, ⟨269, true, (145113/1000000)⟩, ⟨689, true, (386827/1000000)⟩, ⟨16, true, (157323/1000000)⟩, ⟨247, true, (96263/250000)⟩, ⟨478, true, (53629/500000)⟩, ⟨468, true, (53629/500000)⟩, ⟨134, false, (686021/1000000)⟩, ⟨189, true, (150449/500000)⟩, ⟨149, true, (279587/1000000)⟩, ⟨34, true, (84081/250000)⟩, ⟨24, true, (297663/1000000)⟩, ⟨257, true, (130299/1000000)⟩, ⟨369, true, (130639/1000000)⟩, ⟨129, true, (118691/1000000)⟩, ⟨248, true, (110323/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 19, 20, 21, 22, 23, 24, 29, 31, 34, 36, 43, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [64, 6, 48], ⟨15, true, (343323/1000000)⟩⟩, ⟨.polynomial 44, [61, 12, 24], ⟨239, true, (23047/62500)⟩⟩, ⟨.polynomial 0, [60, 59, 10], ⟨245, true, (212741/500000)⟩⟩, ⟨.polynomial 45, [25, 8, 49], ⟨259, true, (92113/250000)⟩⟩, ⟨.polynomial 46, [13, 56, 48], ⟨389, true, (16969/40000)⟩⟩, ⟨.polynomial 47, [12, 54, 53], ⟨145, true, (39277/125000)⟩⟩, ⟨.polynomial 2, [73, 9, 8, 30, 40], ⟨29, true, (23739/200000)⟩⟩, ⟨.polynomial 4, [65, 3, 11, 64, 43], ⟨269, true, (36279/250000)⟩⟩]
def state41 : List Endpoint := [⟨269, true, (36279/250000)⟩, ⟨29, true, (23739/200000)⟩, ⟨145, true, (39277/125000)⟩, ⟨389, true, (16969/40000)⟩, ⟨259, true, (92113/250000)⟩, ⟨245, true, (212741/500000)⟩, ⟨239, true, (23047/62500)⟩, ⟨15, true, (343323/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [66, 11, 33, 0, 43], ⟨268, true, (18717/200000)⟩⟩, ⟨.polynomial 10, [34, 59, 13, 60, 45], ⟨489, true, (4413/40000)⟩⟩, ⟨.polynomial 11, [66, 61, 65, 4, 42], ⟨148, true, (30227/200000)⟩⟩, ⟨.polynomial 59, [12, 5, 10, 67, 42], ⟨14, true, (38321/125000)⟩⟩, ⟨.polynomial 14, [12, 63, 75, 67, 42], ⟨48, true, (131679/1000000)⟩⟩, ⟨.polynomial 15, [72, 3, 16, 68, 41], ⟨248, true, (4413/40000)⟩⟩, ⟨.polynomial 16, [7, 33, 76, 18, 55], ⟨129, true, (14837/125000)⟩⟩, ⟨.polynomial 17, [13, 59, 18, 67, 43], ⟨279, true, (36289/250000)⟩⟩]
def state42 : List Endpoint := [⟨279, true, (36289/250000)⟩, ⟨129, true, (14837/125000)⟩, ⟨248, true, (4413/40000)⟩, ⟨48, true, (131679/1000000)⟩, ⟨14, true, (38321/125000)⟩, ⟨148, true, (30227/200000)⟩, ⟨489, true, (4413/40000)⟩, ⟨268, true, (18717/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [20, 60, 0, 6, 49], ⟨479, true, (93591/1000000)⟩⟩, ⟨.polynomial 21, [71, 83, 16, 77, 18, 74, 60], ⟨126, true, (133689/1000000)⟩⟩, ⟨.polynomial 22, [34, 11, 79, 22, 5, 10, 51], ⟨46, true, (349/3125)⟩⟩, ⟨.polynomial 23, [68, 22, 34, 4, 8, 3, 54], ⟨178, true, (57457/500000)⟩⟩, ⟨.polynomial 56, [6, 43, 10, 80, 24, 30, 53], ⟨346, true, (65941/500000)⟩⟩, ⟨.polynomial 26, [39, 81, 24, 74, 6, 31, 55], ⟨369, true, (130681/1000000)⟩⟩, ⟨.polynomial 51, [81, 5, 17, 36, 20, 37, 55], ⟨347, true, (241873/1000000)⟩⟩, ⟨.polynomial 28, [44, 69, 27, 87, 16, 30, 64], ⟨257, true, (130339/1000000)⟩⟩]
def state43 : List Endpoint := [⟨257, true, (130339/1000000)⟩, ⟨347, true, (241873/1000000)⟩, ⟨369, true, (130681/1000000)⟩, ⟨346, true, (65941/500000)⟩, ⟨178, true, (57457/500000)⟩, ⟨46, true, (349/3125)⟩, ⟨126, true, (133689/1000000)⟩, ⟨479, true, (93591/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [21, 36, 74, 15, 20, 40, 59], ⟨568, true, (60813/250000)⟩⟩, ⟨.polynomial 60, [45, 70, 13, 77, 26, 8, 42], ⟨79, true, (133991/1000000)⟩⟩, ⟨.polynomial 30, [92, 7, 84], ⟨24, true, (3721/12500)⟩⟩, ⟨.polynomial 52, [93, 88, 18], ⟨28, true, (55917/200000)⟩⟩, ⟨.polynomial 57, [93, 9, 7], ⟨34, true, (168281/500000)⟩⟩, ⟨.polynomial 33, [89, 21, 7], ⟨239, true, (368797/1000000)⟩⟩, ⟨.polynomial 35, [87, 21, 5], ⟨258, true, (429837/1000000)⟩⟩, ⟨.polynomial 36, [7, 15, 77], ⟨259, true, (73699/200000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (73699/200000)⟩, ⟨258, true, (429837/1000000)⟩, ⟨239, true, (368797/1000000)⟩, ⟨34, true, (168281/500000)⟩, ⟨28, true, (55917/200000)⟩, ⟨24, true, (3721/12500)⟩, ⟨79, true, (133991/1000000)⟩, ⟨568, true, (60813/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [9, 84, 15], ⟨349, true, (26779/62500)⟩⟩, ⟨.polynomial 54, [82, 16, 78], ⟨149, true, (279591/1000000)⟩⟩, ⟨.polynomial 38, [14, 79, 78], ⟨189, true, (150457/500000)⟩⟩, ⟨.polynomial 58, [29], ⟨134, false, (85723/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 89, 49, 101, 23, 91, 25], ⟨468, true, (107273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 85, 43, 101, 24, 88, 26], ⟨478, true, (107273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 84, 12, 102, 11, 35, 42], ⟨247, true, (192677/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [78, 85, 13, 103, 105, 96, 31], ⟨267, true, (100683/1000000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (100683/1000000)⟩, ⟨247, true, (192677/500000)⟩, ⟨478, true, (107273/1000000)⟩, ⟨468, true, (107273/1000000)⟩, ⟨134, false, (85723/125000)⟩, ⟨189, true, (150457/500000)⟩, ⟨149, true, (279591/1000000)⟩, ⟨349, true, (26779/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨267, true, (100683/1000000)⟩, ⟨247, true, (192677/500000)⟩, ⟨478, true, (107273/1000000)⟩, ⟨468, true, (107273/1000000)⟩, ⟨134, false, (85723/125000)⟩, ⟨189, true, (150457/500000)⟩, ⟨149, true, (279591/1000000)⟩, ⟨349, true, (26779/62500)⟩, ⟨259, true, (73699/200000)⟩, ⟨258, true, (429837/1000000)⟩, ⟨239, true, (368797/1000000)⟩, ⟨34, true, (168281/500000)⟩, ⟨28, true, (55917/200000)⟩, ⟨24, true, (3721/12500)⟩, ⟨79, true, (133991/1000000)⟩, ⟨257, true, (130339/1000000)⟩, ⟨369, true, (130681/1000000)⟩, ⟨126, true, (133689/1000000)⟩, ⟨479, true, (93591/1000000)⟩, ⟨279, true, (36289/250000)⟩, ⟨129, true, (14837/125000)⟩, ⟨248, true, (4413/40000)⟩, ⟨389, true, (16969/40000)⟩, ⟨245, true, (212741/500000)⟩, ⟨15, true, (343323/1000000)⟩, ⟨13, true, (343323/1000000)⟩, ⟨289, true, (708219/1000000)⟩, ⟨249, true, (708219/1000000)⟩, ⟨456, true, (119741/500000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨35, false, (212211/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33349074729/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22, 23, 24, 25, 26, 35, 37, 39, 41, 43, 44, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [42, 49, 14, 67, 12, 9, 26], ⟨278, true, (74939/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 31, 61, 64, 71, 26, 25], ⟨16, true, (19667/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 58, 19, 65, 29, 9, 8], ⟨469, true, (374349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 59, 20, 66, 22, 58, 51], ⟨679, true, (10069/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [44, 60, 21, 67, 30, 26, 9], ⟨689, true, (38711/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [44, 33, 65, 66, 32, 13], ⟨269, true, (72561/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [44, 3, 0, 67, 27, 32], ⟨268, true, (46793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 4, 1, 68, 69, 65, 29], ⟨368, true, (12821/100000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (12821/100000)⟩, ⟨268, true, (46793/500000)⟩, ⟨269, true, (72561/500000)⟩, ⟨689, true, (38711/100000)⟩, ⟨679, true, (10069/100000)⟩, ⟨469, true, (374349/1000000)⟩, ⟨16, true, (19667/125000)⟩, ⟨278, true, (74939/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 26, 27, 9, 70, 66, 30], ⟨378, true, (238897/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [45, 4, 3, 2, 32, 63, 62], ⟨456, true, (120059/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 57, 29, 9, 33, 64, 63], ⟨457, true, (128343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 60, 66, 40, 36, 35, 76], ⟨17, true, (19667/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 59, 67, 3, 22, 38], ⟨279, true, (145163/1000000)⟩⟩, ⟨.polynomial 39, [13, 9], ⟨249, true, (708223/1000000)⟩⟩, ⟨.polynomial 40, [14, 10], ⟨289, true, (708223/1000000)⟩⟩, ⟨.polynomial 55, [84, 79, 8], ⟨28, true, (139793/500000)⟩⟩]
def state47 : List Endpoint := [⟨28, true, (139793/500000)⟩, ⟨289, true, (708223/1000000)⟩, ⟨249, true, (708223/1000000)⟩, ⟨279, true, (145163/1000000)⟩, ⟨17, true, (19667/125000)⟩, ⟨457, true, (128343/1000000)⟩, ⟨456, true, (120059/500000)⟩, ⟨378, true, (238897/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 41, [84, 14, 72], ⟨13, true, (42917/125000)⟩⟩, ⟨.polynomial 42, [85, 81, 9], ⟨38, true, (31421/100000)⟩⟩, ⟨.polynomial 43, [85, 6, 69], ⟨15, true, (42917/125000)⟩⟩, ⟨.polynomial 44, [82, 13, 35], ⟨239, true, (368803/1000000)⟩⟩, ⟨.polynomial 0, [81, 80, 10], ⟨245, true, (213059/500000)⟩⟩, ⟨.polynomial 45, [36, 8, 70], ⟨259, true, (184251/500000)⟩⟩, ⟨.polynomial 46, [13, 77, 69], ⟨389, true, (424897/1000000)⟩⟩, ⟨.polynomial 47, [12, 75, 74], ⟨145, true, (314343/1000000)⟩⟩]
def state48 : List Endpoint := [⟨145, true, (314343/1000000)⟩, ⟨389, true, (424897/1000000)⟩, ⟨259, true, (184251/500000)⟩, ⟨245, true, (213059/500000)⟩, ⟨239, true, (368803/1000000)⟩, ⟨15, true, (42917/125000)⟩, ⟨38, true, (31421/100000)⟩, ⟨13, true, (42917/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 2, [94, 9, 8, 44, 61], ⟨29, true, (59349/500000)⟩⟩, ⟨.polynomial 4, [86, 3, 11, 85, 64], ⟨269, true, (145123/1000000)⟩⟩, ⟨.polynomial 49, [87, 11, 47, 0, 64], ⟨268, true, (93587/1000000)⟩⟩, ⟨.polynomial 10, [48, 80, 13, 81, 66], ⟨489, true, (55163/500000)⟩⟩, ⟨.polynomial 11, [87, 82, 86, 4, 63], ⟨148, true, (3779/25000)⟩⟩, ⟨.polynomial 59, [12, 5, 10, 88, 63], ⟨14, true, (306631/1000000)⟩⟩, ⟨.polynomial 14, [12, 84, 96, 88, 63], ⟨48, true, (65853/500000)⟩⟩, ⟨.polynomial 15, [93, 3, 16, 89, 62], ⟨248, true, (55163/500000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (55163/500000)⟩, ⟨48, true, (65853/500000)⟩, ⟨14, true, (306631/1000000)⟩, ⟨148, true, (3779/25000)⟩, ⟨489, true, (55163/500000)⟩, ⟨268, true, (93587/1000000)⟩, ⟨269, true, (145123/1000000)⟩, ⟨29, true, (59349/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 16, [7, 38, 97, 18, 76], ⟨129, true, (59349/500000)⟩⟩, ⟨.polynomial 17, [13, 80, 18, 88, 64], ⟨279, true, (36291/250000)⟩⟩, ⟨.polynomial 50, [20, 81, 0, 6, 70], ⟨479, true, (11699/125000)⟩⟩, ⟨.polynomial 21, [92, 104, 16, 98, 18, 95, 81], ⟨126, true, (33423/250000)⟩⟩, ⟨.polynomial 22, [39, 11, 100, 22, 5, 10, 72], ⟨46, true, (13961/125000)⟩⟩, ⟨.polynomial 23, [89, 22, 39, 4, 8, 3, 75], ⟨178, true, (57461/500000)⟩⟩, ⟨.polynomial 56, [6, 54, 10, 101, 24, 30, 74], ⟨346, true, (65999/500000)⟩⟩, ⟨.polynomial 26, [44, 102, 24, 95, 6, 31, 76], ⟨369, true, (65351/500000)⟩⟩]
def state50 : List Endpoint := [⟨369, true, (65351/500000)⟩, ⟨346, true, (65999/500000)⟩, ⟨178, true, (57461/500000)⟩, ⟨46, true, (13961/125000)⟩, ⟨126, true, (33423/250000)⟩, ⟨479, true, (11699/125000)⟩, ⟨279, true, (36291/250000)⟩, ⟨129, true, (59349/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨369, true, (65351/500000)⟩, ⟨346, true, (65999/500000)⟩, ⟨178, true, (57461/500000)⟩, ⟨46, true, (13961/125000)⟩, ⟨126, true, (33423/250000)⟩, ⟨479, true, (11699/125000)⟩, ⟨279, true, (36291/250000)⟩, ⟨129, true, (59349/500000)⟩, ⟨248, true, (55163/500000)⟩, ⟨48, true, (65853/500000)⟩, ⟨14, true, (306631/1000000)⟩, ⟨148, true, (3779/25000)⟩, ⟨489, true, (55163/500000)⟩, ⟨268, true, (93587/1000000)⟩, ⟨269, true, (145123/1000000)⟩, ⟨29, true, (59349/500000)⟩, ⟨145, true, (314343/1000000)⟩, ⟨389, true, (424897/1000000)⟩, ⟨259, true, (184251/500000)⟩, ⟨245, true, (213059/500000)⟩, ⟨239, true, (368803/1000000)⟩, ⟨15, true, (42917/125000)⟩, ⟨13, true, (42917/125000)⟩, ⟨289, true, (708223/1000000)⟩, ⟨249, true, (708223/1000000)⟩, ⟨17, true, (19667/125000)⟩, ⟨457, true, (128343/1000000)⟩, ⟨456, true, (120059/500000)⟩, ⟨689, true, (38711/100000)⟩, ⟨16, true, (19667/125000)⟩, ⟨247, true, (192677/500000)⟩, ⟨478, true, (107273/1000000)⟩, ⟨468, true, (107273/1000000)⟩, ⟨134, false, (85723/125000)⟩, ⟨34, true, (168281/500000)⟩, ⟨24, true, (3721/12500)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨15, false, (39425196213/62500000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 30, 35, 38, 41, 42, 43, 44, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [67, 5, 17, 30, 20, 31, 43], ⟨347, true, (30291/125000)⟩⟩, ⟨.polynomial 28, [36, 56, 25, 73, 16, 27, 52], ⟨257, true, (3259/25000)⟩⟩, ⟨.polynomial 48, [21, 30, 61, 15, 20, 34, 47], ⟨568, true, (60921/250000)⟩⟩, ⟨.polynomial 60, [37, 57, 13, 64, 25, 8, 36], ⟨79, true, (419/3125)⟩⟩, ⟨.polynomial 30, [78, 7, 70], ⟨24, true, (37211/125000)⟩⟩, ⟨.polynomial 52, [79, 74, 18], ⟨28, true, (279587/1000000)⟩⟩, ⟨.polynomial 57, [79, 9, 7], ⟨34, true, (168343/500000)⟩⟩, ⟨.polynomial 33, [75, 21, 7], ⟨239, true, (14753/40000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (14753/40000)⟩, ⟨34, true, (168343/500000)⟩, ⟨28, true, (279587/1000000)⟩, ⟨24, true, (37211/125000)⟩, ⟨79, true, (419/3125)⟩, ⟨568, true, (60921/250000)⟩, ⟨257, true, (3259/25000)⟩, ⟨347, true, (30291/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [73, 21, 5], ⟨258, true, (430271/1000000)⟩⟩, ⟨.polynomial 36, [7, 15, 64], ⟨259, true, (92131/250000)⟩⟩, ⟨.polynomial 53, [9, 71, 15], ⟨349, true, (10723/25000)⟩⟩, ⟨.polynomial 54, [69, 16, 65], ⟨149, true, (34949/125000)⟩⟩, ⟨.polynomial 38, [14, 66, 65], ⟨189, true, (150461/500000)⟩⟩, ⟨.polynomial 58, [29], ⟨134, false, (685657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 76, 43, 87, 23, 77, 25], ⟨468, true, (107281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 72, 40, 87, 24, 75, 26], ⟨478, true, (107281/1000000)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (107281/1000000)⟩, ⟨468, true, (107281/1000000)⟩, ⟨134, false, (685657/1000000)⟩, ⟨189, true, (150461/500000)⟩, ⟨149, true, (34949/125000)⟩, ⟨349, true, (10723/25000)⟩, ⟨259, true, (92131/250000)⟩, ⟨258, true, (430271/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 71, 12, 88, 11, 35, 40], ⟨247, true, (385513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 72, 13, 89, 91, 82, 31], ⟨267, true, (25171/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [67, 73, 14, 90, 12, 9, 41], ⟨278, true, (374811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 56, 84, 87, 94, 41, 40], ⟨16, true, (157339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 82, 24, 88, 44, 9, 8], ⟨469, true, (23403/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 83, 25, 89, 27, 82, 75], ⟨679, true, (100691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 84, 26, 90, 45, 39, 9], ⟨689, true, (387259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 50, 88, 89, 47, 13], ⟨269, true, (72563/500000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (72563/500000)⟩, ⟨689, true, (387259/1000000)⟩, ⟨679, true, (100691/1000000)⟩, ⟨469, true, (23403/62500)⟩, ⟨16, true, (157339/1000000)⟩, ⟨278, true, (374811/1000000)⟩, ⟨267, true, (25171/250000)⟩, ⟨247, true, (385513/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨269, true, (72563/500000)⟩, ⟨689, true, (387259/1000000)⟩, ⟨679, true, (100691/1000000)⟩, ⟨469, true, (23403/62500)⟩, ⟨16, true, (157339/1000000)⟩, ⟨278, true, (374811/1000000)⟩, ⟨267, true, (25171/250000)⟩, ⟨247, true, (385513/1000000)⟩, ⟨478, true, (107281/1000000)⟩, ⟨468, true, (107281/1000000)⟩, ⟨134, false, (685657/1000000)⟩, ⟨189, true, (150461/500000)⟩, ⟨149, true, (34949/125000)⟩, ⟨239, true, (14753/40000)⟩, ⟨34, true, (168343/500000)⟩, ⟨24, true, (37211/125000)⟩, ⟨257, true, (3259/25000)⟩, ⟨369, true, (65351/500000)⟩, ⟨126, true, (33423/250000)⟩, ⟨479, true, (11699/125000)⟩, ⟨279, true, (36291/250000)⟩, ⟨129, true, (59349/500000)⟩, ⟨248, true, (55163/500000)⟩, ⟨489, true, (55163/500000)⟩, ⟨389, true, (424897/1000000)⟩, ⟨245, true, (213059/500000)⟩, ⟨15, true, (42917/125000)⟩, ⟨13, true, (42917/125000)⟩, ⟨289, true, (708223/1000000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨345, false, (14575350667/31250000000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 22, 24, 28, 29, 30, 31, 32, 36, 41, 43, 45, 46, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [38, 3, 0, 58, 22, 28], ⟨268, true, (23397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [39, 4, 1, 59, 60, 56, 25], ⟨368, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [40, 21, 22, 9, 61, 57, 26], ⟨378, true, (239253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [39, 4, 3, 2, 28, 55, 54], ⟨456, true, (30057/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [40, 49, 24, 9, 29, 56, 55], ⟨457, true, (128411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 52, 58, 34, 32, 31, 67], ⟨17, true, (157339/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [37, 51, 59, 3, 19, 34], ⟨279, true, (145167/1000000)⟩⟩, ⟨.polynomial 39, [13, 9], ⟨249, true, (28329/40000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (28329/40000)⟩, ⟨279, true, (145167/1000000)⟩, ⟨17, true, (157339/1000000)⟩, ⟨457, true, (128411/1000000)⟩, ⟨456, true, (30057/125000)⟩, ⟨378, true, (239253/1000000)⟩, ⟨368, true, (128281/1000000)⟩, ⟨268, true, (23397/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [14, 10], ⟨289, true, (28329/40000)⟩⟩, ⟨.polynomial 55, [75, 70, 8], ⟨28, true, (69897/250000)⟩⟩, ⟨.polynomial 41, [75, 14, 64], ⟨13, true, (343339/1000000)⟩⟩, ⟨.polynomial 42, [76, 72, 9], ⟨38, true, (314281/1000000)⟩⟩, ⟨.polynomial 43, [76, 6, 61], ⟨15, true, (343339/1000000)⟩⟩, ⟨.polynomial 44, [73, 13, 30], ⟨239, true, (92207/250000)⟩⟩, ⟨.polynomial 0, [72, 71, 10], ⟨245, true, (53307/125000)⟩⟩, ⟨.polynomial 45, [31, 8, 62], ⟨259, true, (368527/1000000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (368527/1000000)⟩, ⟨245, true, (53307/125000)⟩, ⟨239, true, (92207/250000)⟩, ⟨15, true, (343339/1000000)⟩, ⟨38, true, (314281/1000000)⟩, ⟨13, true, (343339/1000000)⟩, ⟨28, true, (69897/250000)⟩, ⟨289, true, (28329/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 46, [13, 69, 61], ⟨389, true, (425253/1000000)⟩⟩, ⟨.polynomial 47, [12, 67, 66], ⟨145, true, (314411/1000000)⟩⟩, ⟨.polynomial 2, [85, 9, 8, 39, 55], ⟨29, true, (118699/1000000)⟩⟩, ⟨.polynomial 4, [77, 3, 11, 76, 58], ⟨269, true, (145127/1000000)⟩⟩, ⟨.polynomial 11, [76, 72, 75, 2, 55], ⟨148, true, (75587/500000)⟩⟩, ⟨.polynomial 59, [10, 3, 8, 77, 55], ⟨14, true, (306661/1000000)⟩⟩, ⟨.polynomial 14, [10, 74, 85, 77, 55], ⟨48, true, (3293/25000)⟩⟩, ⟨.polynomial 16, [4, 35, 85, 15, 66], ⟨129, true, (118699/1000000)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (118699/1000000)⟩, ⟨48, true, (3293/25000)⟩, ⟨14, true, (306661/1000000)⟩, ⟨148, true, (75587/500000)⟩, ⟨269, true, (145127/1000000)⟩, ⟨29, true, (118699/1000000)⟩, ⟨145, true, (314411/1000000)⟩, ⟨389, true, (425253/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 17, [10, 69, 15, 77, 55], ⟨279, true, (9073/62500)⟩⟩, ⟨.polynomial 50, [17, 70, 0, 48, 61], ⟨479, true, (93593/1000000)⟩⟩, ⟨.polynomial 22, [35, 7, 87, 18, 3, 6, 62], ⟨46, true, (111693/1000000)⟩⟩, ⟨.polynomial 23, [77, 18, 35, 3, 6, 2, 65], ⟨178, true, (114927/1000000)⟩⟩, ⟨.polynomial 56, [50, 45, 51, 88, 20, 26, 64], ⟨346, true, (66029/500000)⟩⟩, ⟨.polynomial 26, [40, 89, 20, 83, 5, 27, 66], ⟨369, true, (65357/500000)⟩⟩, ⟨.polynomial 51, [89, 4, 13, 37, 16, 38, 66], ⟨347, true, (242569/1000000)⟩⟩, ⟨.polynomial 28, [46, 78, 23, 95, 12, 26, 74], ⟨257, true, (130371/1000000)⟩⟩]
def state57 : List Endpoint := [⟨257, true, (130371/1000000)⟩, ⟨347, true, (242569/1000000)⟩, ⟨369, true, (65357/500000)⟩, ⟨346, true, (66029/500000)⟩, ⟨178, true, (114927/1000000)⟩, ⟨46, true, (111693/1000000)⟩, ⟨479, true, (93593/1000000)⟩, ⟨279, true, (9073/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [17, 33, 83, 31, 16, 41, 70], ⟨568, true, (243913/1000000)⟩⟩, ⟨.polynomial 60, [47, 79, 11, 86, 22, 7, 43], ⟨79, true, (134127/1000000)⟩⟩, ⟨.polynomial 30, [100, 7, 92], ⟨24, true, (297693/1000000)⟩⟩, ⟨.polynomial 57, [100, 8, 6], ⟨34, true, (336751/1000000)⟩⟩, ⟨.polynomial 35, [93, 35, 3], ⟨258, true, (430501/1000000)⟩⟩, ⟨.polynomial 36, [5, 12, 84], ⟨259, true, (368539/1000000)⟩⟩, ⟨.polynomial 53, [7, 91, 12], ⟨349, true, (214581/500000)⟩⟩, ⟨.polynomial 54, [89, 13, 85], ⟨149, true, (279593/1000000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (279593/1000000)⟩, ⟨349, true, (214581/500000)⟩, ⟨259, true, (368539/1000000)⟩, ⟨258, true, (430501/1000000)⟩, ⟨34, true, (336751/1000000)⟩, ⟨24, true, (297693/1000000)⟩, ⟨79, true, (134127/1000000)⟩, ⟨568, true, (243913/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨149, true, (279593/1000000)⟩, ⟨349, true, (214581/500000)⟩, ⟨259, true, (368539/1000000)⟩, ⟨258, true, (430501/1000000)⟩, ⟨34, true, (336751/1000000)⟩, ⟨24, true, (297693/1000000)⟩, ⟨79, true, (134127/1000000)⟩, ⟨369, true, (65357/500000)⟩, ⟨178, true, (114927/1000000)⟩, ⟨479, true, (93593/1000000)⟩, ⟨279, true, (9073/62500)⟩, ⟨129, true, (118699/1000000)⟩, ⟨48, true, (3293/25000)⟩, ⟨148, true, (75587/500000)⟩, ⟨269, true, (145127/1000000)⟩, ⟨145, true, (314411/1000000)⟩, ⟨389, true, (425253/1000000)⟩, ⟨245, true, (53307/125000)⟩, ⟨15, true, (343339/1000000)⟩, ⟨13, true, (343339/1000000)⟩, ⟨28, true, (69897/250000)⟩, ⟨289, true, (28329/40000)⟩, ⟨249, true, (28329/40000)⟩, ⟨456, true, (30057/125000)⟩, ⟨268, true, (23397/250000)⟩, ⟨16, true, (157339/1000000)⟩, ⟨126, true, (33423/250000)⟩, ⟨489, true, (55163/500000)⟩, ⟨357, true, (157337/1000000)⟩, ⟨356, true, (157337/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (361849/500000)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157676787297/250000000000)⟩, ⟨235, false, (361849/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨13, false, (39425196213/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 10, 12, 14, 15, 16, 17, 19, 20, 22, 23, 25, 27, 29, 30, 31, 32, 36, 39, 44, 58, 63, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 38, [8, 44, 43], ⟨189, true, (300927/1000000)⟩⟩, ⟨.polynomial 58, [16], ⟨134, false, (685589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [44, 54, 27, 65, 14, 55, 15], ⟨468, true, (21457/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [43, 48, 9, 65, 8, 20, 25], ⟨247, true, (192799/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [44, 49, 10, 66, 68, 59, 18], ⟨267, true, (20137/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [45, 50, 11, 67, 25, 8, 26], ⟨278, true, (46859/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 35, 61, 64, 71, 25, 24], ⟨16, true, (7867/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [45, 59, 33, 65, 29, 8, 7], ⟨469, true, (749/2000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (749/2000)⟩, ⟨16, true, (7867/50000)⟩, ⟨278, true, (46859/125000)⟩, ⟨267, true, (20137/200000)⟩, ⟨247, true, (192799/500000)⟩, ⟨468, true, (21457/200000)⟩, ⟨134, false, (685589/1000000)⟩, ⟨189, true, (300927/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 60, 34, 66, 18, 59, 52], ⟨679, true, (25173/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [47, 61, 35, 67, 30, 25, 8], ⟨689, true, (193669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 33, 65, 66, 32, 12], ⟨269, true, (145129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [47, 3, 0, 67, 68, 64, 27], ⟨368, true, (128319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 21, 22, 8, 69, 65, 28], ⟨378, true, (119721/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [47, 3, 2, 37, 30, 63, 62], ⟨456, true, (60159/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 57, 24, 8, 31, 64, 63], ⟨457, true, (128447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 60, 66, 43, 34, 33, 75], ⟨17, true, (7867/50000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (7867/50000)⟩, ⟨457, true, (128447/1000000)⟩, ⟨456, true, (60159/250000)⟩, ⟨378, true, (119721/500000)⟩, ⟨368, true, (128319/1000000)⟩, ⟨269, true, (145129/1000000)⟩, ⟨689, true, (193669/500000)⟩, ⟨679, true, (25173/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨17, true, (7867/50000)⟩, ⟨457, true, (128447/1000000)⟩, ⟨456, true, (60159/250000)⟩, ⟨378, true, (119721/500000)⟩, ⟨368, true, (128319/1000000)⟩, ⟨269, true, (145129/1000000)⟩, ⟨679, true, (25173/250000)⟩, ⟨16, true, (7867/50000)⟩, ⟨267, true, (20137/200000)⟩, ⟨468, true, (21457/200000)⟩, ⟨134, false, (685589/1000000)⟩, ⟨189, true, (300927/1000000)⟩, ⟨149, true, (279593/1000000)⟩, ⟨34, true, (336751/1000000)⟩, ⟨24, true, (297693/1000000)⟩, ⟨369, true, (65357/500000)⟩, ⟨129, true, (118699/1000000)⟩, ⟨28, true, (69897/250000)⟩, ⟨489, true, (55163/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (3206487849/6875000000)⟩, ⟨135, false, (212211/250000)⟩, ⟨289, false, (437427/500000)⟩, ⟨128, false, (2294798748941/2750000000000)⟩, ⟨249, false, (437427/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨49, false, (417238893253/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (110938713263/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (95232879117/275000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 20, 21, 23, 27, 36, 43, 46, 48, 49, 50, 51, 52, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 39, [8, 6], ⟨249, true, (708227/1000000)⟩⟩, ⟨.polynomial 40, [9, 7], ⟨289, true, (708227/1000000)⟩⟩, ⟨.polynomial 41, [48, 9, 37], ⟨13, true, (17167/50000)⟩⟩, ⟨.polynomial 42, [49, 45, 7], ⟨38, true, (314319/1000000)⟩⟩, ⟨.polynomial 43, [49, 4, 35], ⟨15, true, (17167/50000)⟩⟩, ⟨.polynomial 44, [46, 10, 20], ⟨239, true, (368843/1000000)⟩⟩, ⟨.polynomial 0, [45, 44, 8], ⟨245, true, (106659/250000)⟩⟩, ⟨.polynomial 46, [10, 41, 34], ⟨389, true, (212721/500000)⟩⟩]
def state61 : List Endpoint := [⟨389, true, (212721/500000)⟩, ⟨245, true, (106659/250000)⟩, ⟨239, true, (368843/1000000)⟩, ⟨15, true, (17167/50000)⟩, ⟨38, true, (314319/1000000)⟩, ⟨13, true, (17167/50000)⟩, ⟨289, true, (708227/1000000)⟩, ⟨249, true, (708227/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 47, [9, 40, 39], ⟨145, true, (314447/1000000)⟩⟩, ⟨.polynomial 2, [57, 7, 26, 25, 32], ⟨29, true, (1187/10000)⟩⟩, ⟨.polynomial 59, [7, 1, 5, 47, 31], ⟨14, true, (306677/1000000)⟩⟩, ⟨.polynomial 14, [7, 44, 55, 47, 31], ⟨48, true, (131727/1000000)⟩⟩, ⟨.polynomial 16, [2, 24, 55, 11, 38], ⟨129, true, (1187/10000)⟩⟩, ⟨.polynomial 17, [7, 40, 11, 47, 32], ⟨279, true, (14517/100000)⟩⟩, ⟨.polynomial 50, [13, 41, 0, 32, 36], ⟨479, true, (46797/500000)⟩⟩, ⟨.polynomial 22, [24, 5, 57, 14, 3, 20, 37], ⟨46, true, (22339/200000)⟩⟩]
def state62 : List Endpoint := [⟨46, true, (22339/200000)⟩, ⟨479, true, (46797/500000)⟩, ⟨279, true, (14517/100000)⟩, ⟨129, true, (1187/10000)⟩, ⟨48, true, (131727/1000000)⟩, ⟨14, true, (306677/1000000)⟩, ⟨29, true, (1187/10000)⟩, ⟨145, true, (314447/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 26, [27, 57, 14, 51, 3, 20, 39], ⟨369, true, (817/6250)⟩⟩, ⟨.polynomial 28, [31, 46, 16, 62, 7, 18, 43], ⟨257, true, (130377/1000000)⟩⟩, ⟨.polynomial 60, [31, 46, 7, 52, 15, 3, 28], ⟨79, true, (16769/125000)⟩⟩, ⟨.polynomial 30, [66, 3, 58], ⟨24, true, (59539/200000)⟩⟩, ⟨.polynomial 61, [65, 1, 49], ⟨59, true, (40019/125000)⟩⟩, ⟨.polynomial 33, [62, 26, 4], ⟨239, true, (368849/1000000)⟩⟩, ⟨.polynomial 36, [4, 8, 51], ⟨259, true, (368547/1000000)⟩⟩, ⟨.polynomial 58, [14], ⟨134, false, (685553/1000000)⟩⟩]
def state63 : List Endpoint := [⟨134, false, (685553/1000000)⟩, ⟨259, true, (368547/1000000)⟩, ⟨239, true, (368849/1000000)⟩, ⟨59, true, (40019/125000)⟩, ⟨24, true, (59539/200000)⟩, ⟨79, true, (16769/125000)⟩, ⟨257, true, (130377/1000000)⟩, ⟨369, true, (817/6250)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨134, false, (685553/1000000)⟩, ⟨259, true, (368547/1000000)⟩, ⟨239, true, (368849/1000000)⟩, ⟨59, true, (40019/125000)⟩, ⟨24, true, (59539/200000)⟩, ⟨79, true, (16769/125000)⟩, ⟨479, true, (46797/500000)⟩, ⟨279, true, (14517/100000)⟩, ⟨389, true, (212721/500000)⟩, ⟨245, true, (106659/250000)⟩, ⟨38, true, (314319/1000000)⟩, ⟨289, true, (708227/1000000)⟩, ⟨249, true, (708227/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨249, false, (437427/500000)⟩, ⟨59, false, (157698498237/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 9, 10, 16, 17, 20, 22, 23, 43, 48, 49, 51, 53, 54, 56, 58, 59, 60, 62, 64, 65, 66, 67, 69, 72, 73] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [15, 17, 5, 28, 4, 9, 12], ⟨247, true, (385643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [15, 7, 8, 0, 25, 23, 9], ⟨378, true, (239543/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [15, 18, 22, 0, 4, 13], ⟨279, true, (145171/1000000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (145171/1000000)⟩, ⟨378, true, (239543/1000000)⟩, ⟨247, true, (385643/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-314319/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-40019/125000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-368849/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-708227/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-368547/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((685553/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-145171/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (314319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((314319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (40019/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((40019/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (368849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((368849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (708227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((708227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (368547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((368547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (685553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((685553/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (145171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((145171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((32179/250000),(90257/200000)), ((25047/200000),(239453/500000)), ((266921/500000),(105957/125000)), ((425257/1000000),(100639/125000)), ((266917/500000),(105957/125000)), ((68589/125000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((416731/500000),1), ((48663/250000),(31657/55000)), ((25047/200000),(59901/125000)), ((809619/1000000),1)]

def box0 : Box := [((64253/500000),(226051/500000)), ((7823/62500),(95999/200000)), ((266817/500000),(212211/250000)), ((425213/1000000),(201881/250000)), ((266789/500000),(212211/250000)), ((13697/25000),(435753/500000)), ((10819/40000),(77217/125000)), ((64187/500000),(108931/250000)), ((270051/1000000),(618381/1000000)), ((1763/3125),(871737/1000000)), ((166679/200000),1), ((12119/62500),(31657/55000)), ((7823/62500),(96297/200000)), ((809557/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(64253/500000)⟩, ⟨1,1,true,(7823/62500)⟩, ⟨2,11,true,(12119/62500)⟩, ⟨3,12,false,(96297/200000)⟩, ⟨4,12,true,(7823/62500)⟩, ⟨5,1,false,(95999/200000)⟩, ⟨6,10,true,(166679/200000)⟩, ⟨6,13,true,(809557/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((64253/500000),(226051/500000)), ((7823/62500),(95999/200000)), ((266817/500000),(848441/1000000)), ((425213/1000000),(50367/62500)), ((266789/500000),(212211/250000)), ((13697/25000),(87149/100000)), ((10819/40000),(308273/500000)), ((64291/500000),(108931/250000)), ((270339/1000000),(618381/1000000)), ((1763/3125),(87149/100000)), ((166679/200000),1), ((12119/62500),(31657/55000)), ((7823/62500),(480297/1000000)), ((809557/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(480297/1000000)⟩, ⟨8,2,false,(848441/1000000)⟩, ⟨9,3,false,(50367/62500)⟩, ⟨10,5,false,(87149/100000)⟩, ⟨11,7,true,(64291/500000)⟩, ⟨12,6,false,(308273/500000)⟩, ⟨13,9,false,(87149/100000)⟩, ⟨14,8,true,(270339/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64291/500000),(226051/500000)), ((7823/62500),(95999/200000)), ((266817/500000),(26501/31250)), ((53153/125000),(50367/62500)), ((266789/500000),(848441/1000000)), ((13697/25000),(87149/100000)), ((135341/500000),(308273/500000)), ((64291/500000),(435233/1000000)), ((270339/1000000),(616961/1000000)), ((22601/40000),(87149/100000)), ((166679/200000),1), ((12119/62500),(31657/55000)), ((7823/62500),(480297/1000000)), ((809557/1000000),1)]
def cutGroup2 : List Cut := [⟨15,9,true,(22601/40000)⟩, ⟨16,8,false,(616961/1000000)⟩, ⟨17,7,false,(435233/1000000)⟩, ⟨18,6,true,(135341/500000)⟩, ⟨19,4,false,(848441/1000000)⟩, ⟨20,3,true,(53153/125000)⟩, ⟨21,0,true,(64291/500000)⟩, ⟨22,2,false,(26501/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64291/500000),(56443/125000)), ((15651/125000),(95999/200000)), ((533771/1000000),(26501/31250)), ((425243/1000000),(50367/62500)), ((266789/500000),(26501/31250)), ((109689/200000),(435673/500000)), ((135341/500000),(308273/500000)), ((64291/500000),(435233/1000000)), ((270339/1000000),(616961/1000000)), ((22601/40000),(87149/100000)), ((166679/200000),1), ((12119/62500),(31657/55000)), ((15651/125000),(480297/1000000)), ((809557/1000000),1)]
def cutGroup3 : List Cut := [⟨23,4,false,(26501/31250)⟩, ⟨24,5,false,(435673/500000)⟩, ⟨25,12,true,(15651/125000)⟩, ⟨26,1,true,(15651/125000)⟩, ⟨27,3,true,(425243/1000000)⟩, ⟨28,2,true,(533771/1000000)⟩, ⟨28,5,true,(109689/200000)⟩, ⟨29,0,false,(56443/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64331/500000),(56443/125000)), ((125221/1000000),(479183/1000000)), ((533771/1000000),(26501/31250)), ((425243/1000000),(50367/62500)), ((533737/1000000),(26501/31250)), ((109689/200000),(435673/500000)), ((135341/500000),(308273/500000)), ((64291/500000),(435233/1000000)), ((270339/1000000),(616961/1000000)), ((22601/40000),(87149/100000)), ((104181/125000),1), ((97229/500000),(31657/55000)), ((125221/1000000),(480297/1000000)), ((404803/500000),1)]
def cutGroup4 : List Cut := [⟨29,4,true,(533737/1000000)⟩, ⟨0,0,true,(64331/500000)⟩, ⟨1,1,true,(125221/1000000)⟩, ⟨2,11,true,(97229/500000)⟩, ⟨4,12,true,(125221/1000000)⟩, ⟨5,1,false,(479183/1000000)⟩, ⟨6,10,true,(104181/125000)⟩, ⟨6,13,true,(404803/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64331/500000),(56443/125000)), ((125221/1000000),(479183/1000000)), ((533771/1000000),(423947/500000)), ((425243/1000000),(12583/15625)), ((533737/1000000),(26501/31250)), ((109689/200000),(108917/125000)), ((135341/500000),(9624/15625)), ((8043/62500),(435233/1000000)), ((33799/125000),(616961/1000000)), ((22601/40000),(108917/125000)), ((104181/125000),1), ((97229/500000),(31657/55000)), ((125221/1000000),(95897/200000)), ((404803/500000),1)]
def cutGroup5 : List Cut := [⟨7,12,false,(95897/200000)⟩, ⟨8,2,false,(423947/500000)⟩, ⟨9,3,false,(12583/15625)⟩, ⟨10,5,false,(108917/125000)⟩, ⟨11,7,true,(8043/62500)⟩, ⟨12,6,false,(9624/15625)⟩, ⟨13,9,false,(108917/125000)⟩, ⟨14,8,true,(33799/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8043/62500),(56443/125000)), ((125221/1000000),(479183/1000000)), ((533771/1000000),(169551/200000)), ((425243/1000000),(12583/15625)), ((533737/1000000),(169551/200000)), ((109689/200000),(108917/125000)), ((33849/125000),(9624/15625)), ((8043/62500),(6796/15625)), ((33799/125000),(308039/500000)), ((282717/500000),(108917/125000)), ((104181/125000),1), ((97229/500000),(31657/55000)), ((125221/1000000),(95897/200000)), ((404803/500000),1)]
def cutGroup6 : List Cut := [⟨15,9,true,(282717/500000)⟩, ⟨16,8,false,(308039/500000)⟩, ⟨17,7,false,(6796/15625)⟩, ⟨18,6,true,(33849/125000)⟩, ⟨19,4,false,(423947/500000)⟩, ⟨21,0,true,(8043/62500)⟩, ⟨22,2,false,(169551/200000)⟩, ⟨23,4,false,(169551/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8043/62500),(56419/125000)), ((25047/200000),(479183/1000000)), ((266913/500000),(169551/200000)), ((425257/1000000),(12583/15625)), ((266907/500000),(169551/200000)), ((137161/250000),(871287/1000000)), ((33849/125000),(9624/15625)), ((8043/62500),(6796/15625)), ((33799/125000),(308039/500000)), ((282717/500000),(108917/125000)), ((104181/125000),1), ((97229/500000),(31657/55000)), ((25047/200000),(95897/200000)), ((404803/500000),1)]
def cutGroup7 : List Cut := [⟨24,5,false,(871287/1000000)⟩, ⟨25,12,true,(25047/200000)⟩, ⟨26,1,true,(25047/200000)⟩, ⟨27,3,true,(425257/1000000)⟩, ⟨28,2,true,(266913/500000)⟩, ⟨28,5,true,(137161/250000)⟩, ⟨29,0,false,(56419/125000)⟩, ⟨29,4,true,(266907/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32179/250000),(56419/125000)), ((25047/200000),(239453/500000)), ((266913/500000),(423853/500000)), ((425257/1000000),(100639/125000)), ((266907/500000),(169551/200000)), ((137161/250000),(871287/1000000)), ((33849/125000),(9624/15625)), ((8043/62500),(6796/15625)), ((33799/125000),(308039/500000)), ((282717/500000),(108917/125000)), ((416731/500000),1), ((48663/250000),(31657/55000)), ((25047/200000),(59901/125000)), ((809619/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(32179/250000)⟩, ⟨2,11,true,(48663/250000)⟩, ⟨5,1,false,(239453/500000)⟩, ⟨6,10,true,(416731/500000)⟩, ⟨6,13,true,(809619/1000000)⟩, ⟨7,12,false,(59901/125000)⟩, ⟨8,2,false,(423853/500000)⟩, ⟨9,3,false,(100639/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32179/250000),(56419/125000)), ((25047/200000),(239453/500000)), ((266913/500000),(423853/500000)), ((425257/1000000),(100639/125000)), ((266907/500000),(169551/200000)), ((137161/250000),(871287/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((416731/500000),1), ((48663/250000),(31657/55000)), ((25047/200000),(59901/125000)), ((809619/1000000),1)]
def cutGroup9 : List Cut := [⟨11,7,true,(32181/250000)⟩, ⟨12,6,false,(38483/62500)⟩, ⟨13,9,false,(217821/250000)⟩, ⟨14,8,true,(135203/500000)⟩, ⟨15,9,true,(565627/1000000)⟩, ⟨16,8,false,(19243/31250)⟩, ⟨17,7,false,(108711/250000)⟩, ⟨18,6,true,(67707/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,4,false,(423853/500000)⟩, ⟨22,2,false,(105957/125000)⟩, ⟨23,4,false,(105957/125000)⟩, ⟨24,5,false,(871267/1000000)⟩, ⟨28,2,true,(266921/500000)⟩, ⟨28,5,true,(68589/125000)⟩, ⟨29,0,false,(90257/200000)⟩, ⟨29,4,true,(266917/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage1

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmppmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmppmppmpmp
