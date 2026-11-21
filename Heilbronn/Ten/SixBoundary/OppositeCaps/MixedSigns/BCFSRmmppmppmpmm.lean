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

/-! The scalar contradiction of the BC/FS route Rmmppmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (645616044619/1000000000000)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨39, false, (12818680693/15625000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨13, false, (324318865577/500000000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21178403979/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (10731133777/62500000000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (856354709/2500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (551584814151/2200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨34, true, (284379375273/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (87580452493/500000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (645616044619/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((645616044619/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (24317069833/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((24317069833/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (642663953089/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((642663953089/1000000000000))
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
    cap_seed hs (3,4,9) true (410617147819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((410617147819/500000000000))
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
    cap_seed hs (2,1,7) false (555638223091/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((555638223091/1000000000000))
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
    cap_seed hs (0,5,8) false (849295174281/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((849295174281/1000000000000))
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
    cap_seed hs (0,4,8) false (138541/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((138541/200000))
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
    cap_seed hs (0,3,9) true (12818680693/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12818680693/15625000000))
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
    cap_seed hs (0,2,4) true (26647838833/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((26647838833/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (21178403979/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-21178403979/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (551584814151/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmppmpm.Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-551584814151/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,1,8⟩
def clause : Clause := [[(1,[249, 189]), (-1,[129, 489]), (-1,[289, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 2 4 7 8 9
def clause : Clause := [[(-1,[478, 29]), (-1,[789, 24]), (1,[489, 27]), (-1,[479, 28])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 8 9 0 3 4 1
def clause : Clause := [[(-1,[34, 189]), (1,[134, 89]), (-1,[14, 389]), (-1,[13, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (-1,[257, 379]), (1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 4 0 5 8 9
def clause : Clause := [[(1,[58, 249]), (-1,[589, 24]), (-1,[89, 245]), (-1,[59, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by simpa [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 58, 42], ⟨245, true, (72973/250000)⟩⟩, ⟨.polynomial 0, [15, 64, 59], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 1, [14, 64, 38], ⟨279, false, (503879/1000000)⟩⟩, ⟨.polynomial 2, [53, 47, 39], ⟨349, true, (178849/500000)⟩⟩, ⟨.polynomial 3, [85, 77, 82, 79, 30], ⟨18, true, (170709/1000000)⟩⟩, ⟨.polynomial 4, [83, 77, 82, 78, 31], ⟨89, true, (170709/1000000)⟩⟩, ⟨.polynomial 5, [94, 61, 92, 66, 19], ⟨29, true, (12949/125000)⟩⟩, ⟨.polynomial 6, [91, 67, 0, 68, 36], ⟨289, true, (61021/200000)⟩⟩]
def state0 : List Endpoint := [⟨289, true, (61021/200000)⟩, ⟨29, true, (12949/125000)⟩, ⟨89, true, (170709/1000000)⟩, ⟨18, true, (170709/1000000)⟩, ⟨349, true, (178849/500000)⟩, ⟨279, false, (503879/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨245, true, (72973/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [74, 68, 73, 69, 17], ⟨234, true, (6457/62500)⟩⟩, ⟨.polynomial 8, [72, 65, 69, 67, 23], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [92, 59, 88, 62, 37], ⟨358, true, (26749/250000)⟩⟩, ⟨.polynomial 10, [94, 58, 91, 62, 36], ⟨346, true, (103821/1000000)⟩⟩, ⟨.polynomial 11, [90, 8, 89, 61, 39], ⟨389, true, (154907/1000000)⟩⟩, ⟨.polynomial 12, [95, 60, 93, 61, 38], ⟨356, true, (76157/500000)⟩⟩, ⟨.polynomial 13, [95, 3, 92, 62, 40], ⟨138, true, (25707/125000)⟩⟩, ⟨.polynomial 14, [6, 50, 75, 64, 23], ⟨248, true, (113689/1000000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (113689/1000000)⟩, ⟨138, true, (25707/125000)⟩, ⟨356, true, (76157/500000)⟩, ⟨389, true, (154907/1000000)⟩, ⟨346, true, (103821/1000000)⟩, ⟨358, true, (26749/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (6457/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [98, 59, 91, 68, 23], ⟨45, true, (107219/500000)⟩⟩, ⟨.polynomial 16, [99, 51, 91, 65, 36], ⟨357, true, (76157/500000)⟩⟩, ⟨.polynomial 17, [80, 48, 71, 54, 15], ⟨478, true, (102989/1000000)⟩⟩, ⟨.polynomial 18, [97, 54, 13, 68, 23], ⟨48, true, (135821/1000000)⟩⟩, ⟨.polynomial 19, [13, 58, 89, 80, 40], ⟨129, true, (5579/50000)⟩⟩, ⟨.polynomial 20, [0, 56, 13, 59, 33], ⟨189, true, (132729/1000000)⟩⟩, ⟨.polynomial 21, [82, 52, 14, 58, 24], ⟨279, true, (7229/50000)⟩⟩, ⟨.polynomial 22, [4, 16, 53, 111, 59, 107, 25], ⟨27, true, (97349/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (97349/1000000)⟩, ⟨279, true, (7229/50000)⟩, ⟨189, true, (132729/1000000)⟩, ⟨129, true, (5579/50000)⟩, ⟨48, true, (135821/1000000)⟩, ⟨478, true, (102989/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨45, true, (107219/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 96, 59, 106, 11, 7, 32], ⟨58, true, (126249/500000)⟩⟩, ⟨.polynomial 24, [55, 8, 60, 99, 61, 0, 42], ⟨478, true, (2139/20000)⟩⟩, ⟨.polynomial 25, [64, 111, 5, 102, 86, 97, 39], ⟨69, true, (7217/62500)⟩⟩, ⟨.polynomial 26, [11, 0, 62, 112, 87, 95, 36], ⟨46, true, (1183/10000)⟩⟩, ⟨.polynomial 27, [80, 98, 71, 107, 79, 102, 35], ⟨47, true, (9473/62500)⟩⟩, ⟨.polynomial 28, [67, 113, 8, 9, 89, 24, 42], ⟨89, true, (242089/1000000)⟩⟩, ⟨.polynomial 29, [111, 88, 77, 117, 110, 89, 46], ⟨16, true, (19981/200000)⟩⟩, ⟨.polynomial 30, [79, 116, 106, 98, 112, 89, 57], ⟨126, true, (116999/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (116999/1000000)⟩, ⟨16, true, (19981/200000)⟩, ⟨89, true, (242089/1000000)⟩, ⟨47, true, (9473/62500)⟩, ⟨46, true, (1183/10000)⟩, ⟨69, true, (7217/62500)⟩, ⟨478, true, (2139/20000)⟩, ⟨58, true, (126249/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 79, 90, 83, 95, 80, 47], ⟨456, true, (36211/200000)⟩⟩, ⟨.polynomial 32, [91, 18, 87, 81, 90, 80, 48], ⟨568, true, (72823/500000)⟩⟩, ⟨.polynomial 33, [72, 101, 13, 22, 94, 81, 47], ⟨369, true, (58427/500000)⟩⟩, ⟨.polynomial 34, [19, 0, 70, 102, 95, 81, 44], ⟨346, true, (118479/1000000)⟩⟩, ⟨.polynomial 35, [123, 72, 110, 96, 12, 76, 56], ⟨257, true, (107331/1000000)⟩⟩, ⟨.polynomial 36, [119, 75, 112, 33, 118, 77, 44], ⟨49, true, (158209/500000)⟩⟩, ⟨.polynomial 37, [1, 73, 91, 78, 95, 74, 50], ⟨578, true, (23359/250000)⟩⟩, ⟨.polynomial 38, [84, 72, 69, 87, 26, 73, 40], ⟨379, true, (9311/100000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (9311/100000)⟩, ⟨578, true, (23359/250000)⟩, ⟨49, true, (158209/500000)⟩, ⟨257, true, (107331/1000000)⟩, ⟨346, true, (118479/1000000)⟩, ⟨369, true, (58427/500000)⟩, ⟨568, true, (72823/500000)⟩, ⟨456, true, (36211/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨379, true, (9311/100000)⟩, ⟨578, true, (23359/250000)⟩, ⟨49, true, (158209/500000)⟩, ⟨346, true, (118479/1000000)⟩, ⟨369, true, (58427/500000)⟩, ⟨568, true, (72823/500000)⟩, ⟨456, true, (36211/200000)⟩, ⟨126, true, (116999/1000000)⟩, ⟨16, true, (19981/200000)⟩, ⟨89, true, (242089/1000000)⟩, ⟨47, true, (9473/62500)⟩, ⟨46, true, (1183/10000)⟩, ⟨69, true, (7217/62500)⟩, ⟨478, true, (2139/20000)⟩, ⟨279, true, (7229/50000)⟩, ⟨189, true, (132729/1000000)⟩, ⟨129, true, (5579/50000)⟩, ⟨48, true, (135821/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨248, true, (113689/1000000)⟩, ⟨138, true, (25707/125000)⟩, ⟨356, true, (76157/500000)⟩, ⟨389, true, (154907/1000000)⟩, ⟨358, true, (26749/250000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (12949/125000)⟩, ⟨456, false, (63/125)⟩, ⟨589, false, (645616044619/1000000000000)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨39, false, (12818680693/15625000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 33, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 86, 87, 88, 89, 91, 92, 93, 94, 98, 100, 103, 104, 106, 107, 108, 109, 114, 115, 118, 120, 121, 122, 124, 125, 126, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 57, 76, 83, 25, 65, 46], ⟨257, true, (29889/250000)⟩⟩, ⟨.polynomial 40, [77, 82, 3, 75, 26, 62, 55], ⟨689, true, (77757/500000)⟩⟩, ⟨.polynomial 41, [71, 83, 86, 69, 89, 7, 53], ⟨168, true, (26793/200000)⟩⟩, ⟨.polynomial 42, [81, 58, 65, 76, 19, 16, 41], ⟨178, true, (38371/250000)⟩⟩, ⟨.polynomial 43, [92, 60, 88, 4, 91, 61, 37], ⟨79, true, (58517/500000)⟩⟩, ⟨.polynomial 44, [93, 60, 28, 0, 90, 62, 49], ⟨379, true, (103459/1000000)⟩⟩, ⟨.polynomial 45, [90, 61, 65, 15, 89, 21, 33], ⟨17, true, (94181/1000000)⟩⟩, ⟨.polynomial 46, [97, 18, 84], ⟨24, true, (3043/10000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (3043/10000)⟩, ⟨17, true, (94181/1000000)⟩, ⟨379, true, (103459/1000000)⟩, ⟨79, true, (58517/500000)⟩, ⟨178, true, (38371/250000)⟩, ⟨168, true, (26793/200000)⟩, ⟨689, true, (77757/500000)⟩, ⟨257, true, (29889/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [94, 19, 11], ⟨34, true, (329779/1000000)⟩⟩, ⟨.polynomial 48, [95, 17, 77], ⟨13, true, (57181/200000)⟩⟩, ⟨.polynomial 49, [20, 5, 70], ⟨49, true, (180801/500000)⟩⟩, ⟨.polynomial 50, [94, 4, 70], ⟨15, true, (280181/1000000)⟩⟩, ⟨.polynomial 51, [95, 7, 69], ⟨59, true, (151517/500000)⟩⟩, ⟨.polynomial 52, [93, 37, 17], ⟨239, true, (340997/1000000)⟩⟩, ⟨.polynomial 53, [91, 89, 20], ⟨245, true, (73411/200000)⟩⟩, ⟨.polynomial 54, [53, 29, 75], ⟨247, false, (638299/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, false, (638299/1000000)⟩, ⟨245, true, (73411/200000)⟩, ⟨239, true, (340997/1000000)⟩, ⟨59, true, (151517/500000)⟩, ⟨15, true, (280181/1000000)⟩, ⟨49, true, (180801/500000)⟩, ⟨13, true, (57181/200000)⟩, ⟨34, true, (329779/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [91, 90, 21], ⟨258, true, (165823/500000)⟩⟩, ⟨.polynomial 56, [16, 31, 74], ⟨259, true, (22321/62500)⟩⟩, ⟨.polynomial 57, [92, 42, 16], ⟨289, true, (379657/1000000)⟩⟩, ⟨.polynomial 58, [32, 79, 74], ⟨489, true, (5859/20000)⟩⟩, ⟨.polynomial 59, [79, 21, 16], ⟨158, true, (4249/12500)⟩⟩, ⟨.polynomial 60, [87], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 99, 33, 112, 107, 101, 92], ⟨368, true, (23793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [76, 97, 104, 113, 12, 99, 3], ⟨469, true, (376963/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (376963/1000000)⟩, ⟨368, true, (23793/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, true, (4249/12500)⟩, ⟨489, true, (5859/20000)⟩, ⟨289, true, (379657/1000000)⟩, ⟨259, true, (22321/62500)⟩, ⟨258, true, (165823/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [77, 98, 105, 114, 19, 38, 79], ⟨679, true, (26631/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [75, 2, 106, 111, 13, 94, 4], ⟨156, true, (66347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [76, 3, 107, 112, 109, 44, 27], ⟨567, true, (102913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 31, 39, 113, 44, 97, 7], ⟨468, true, (24353/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 87, 21, 111, 19, 100, 99], ⟨347, true, (206081/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [74, 88, 22, 112, 114, 52, 49], ⟨378, true, (145803/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 87, 25, 113, 22, 15, 106], ⟨247, true, (371497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 88, 26, 114, 121, 106, 55], ⟨267, true, (24617/250000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (24617/250000)⟩, ⟨247, true, (371497/1000000)⟩, ⟨378, true, (145803/1000000)⟩, ⟨347, true, (206081/1000000)⟩, ⟨468, true, (24353/200000)⟩, ⟨567, true, (102913/1000000)⟩, ⟨156, true, (66347/200000)⟩, ⟨679, true, (26631/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [75, 89, 27, 115, 121, 15, 13], ⟨278, true, (30293/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [76, 90, 28, 116, 44, 39, 9], ⟨467, true, (166709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [76, 55, 109, 114, 125, 24, 22], ⟨16, true, (70331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [76, 103, 42, 115, 20, 107, 101], ⟨456, true, (9419/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [77, 104, 43, 116, 19, 59, 15], ⟨568, true, (172601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 105, 44, 117, 4, 7, 33], ⟨678, true, (21179/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 106, 45, 118, 19, 60, 53], ⟨689, true, (172133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [79, 3, 114, 116, 64, 28, 26], ⟨69, true, (2582/15625)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (2582/15625)⟩, ⟨689, true, (172133/1000000)⟩, ⟨678, true, (21179/125000)⟩, ⟨568, true, (172601/1000000)⟩, ⟨456, true, (9419/50000)⟩, ⟨16, true, (70331/500000)⟩, ⟨467, true, (166709/1000000)⟩, ⟨278, true, (30293/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨69, true, (2582/15625)⟩, ⟨689, true, (172133/1000000)⟩, ⟨678, true, (21179/125000)⟩, ⟨568, true, (172601/1000000)⟩, ⟨456, true, (9419/50000)⟩, ⟨16, true, (70331/500000)⟩, ⟨467, true, (166709/1000000)⟩, ⟨267, true, (24617/250000)⟩, ⟨247, true, (371497/1000000)⟩, ⟨378, true, (145803/1000000)⟩, ⟨347, true, (206081/1000000)⟩, ⟨468, true, (24353/200000)⟩, ⟨567, true, (102913/1000000)⟩, ⟨156, true, (66347/200000)⟩, ⟨679, true, (26631/250000)⟩, ⟨469, true, (376963/1000000)⟩, ⟨368, true, (23793/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, true, (5859/20000)⟩, ⟨289, true, (379657/1000000)⟩, ⟨259, true, (22321/62500)⟩, ⟨247, false, (638299/1000000)⟩, ⟨239, true, (340997/1000000)⟩, ⟨15, true, (280181/1000000)⟩, ⟨13, true, (57181/200000)⟩, ⟨24, true, (3043/10000)⟩, ⟨379, true, (103459/1000000)⟩, ⟨168, true, (26793/200000)⟩, ⟨257, true, (29889/250000)⟩, ⟨578, true, (23359/250000)⟩, ⟨346, true, (118479/1000000)⟩, ⟨369, true, (58427/500000)⟩, ⟨279, true, (7229/50000)⟩, ⟨129, true, (5579/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨248, true, (113689/1000000)⟩, ⟨356, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨589, false, (645616044619/1000000000000)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨39, false, (12818680693/15625000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 28, 30, 32, 34, 37, 39, 41, 43, 44, 54, 56, 58, 59, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 128, 130, 131, 133] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [51, 4, 83, 85, 84, 20], ⟨269, true, (70837/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [52, 5, 84, 86, 54, 82], ⟨356, false, (26181/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [53, 6, 85, 87, 51, 76], ⟨469, false, (313619/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [24, 9, 10, 88, 36, 75, 70], ⟨169, true, (63273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [53, 75, 36, 12, 53], ⟨279, false, (205691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [54, 76, 37, 13, 27, 50], ⟨379, false, (34951/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [55, 77, 38, 14, 41, 24], ⟨478, true, (136323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 75, 33, 41, 31, 30, 97], ⟨17, true, (71651/500000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (71651/500000)⟩, ⟨478, true, (136323/1000000)⟩, ⟨379, false, (34951/100000)⟩, ⟨279, false, (205691/500000)⟩, ⟨169, true, (63273/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨269, true, (70837/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [48, 74, 79, 1, 43, 57], ⟨247, false, (60593/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 75, 80, 2, 93, 28], ⟨279, true, (155369/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 76, 78, 39, 23, 37, 6], ⟨167, true, (157171/1000000)⟩⟩, ⟨.polynomial 61, [36, 62], ⟨25, true, (190779/1000000)⟩⟩, ⟨.polynomial 62, [19, 26], ⟨249, true, (355921/500000)⟩⟩, ⟨.polynomial 63, [105, 18, 90], ⟨13, true, (163331/500000)⟩⟩, ⟨.polynomial 64, [106, 103, 30], ⟨38, true, (60993/200000)⟩⟩, ⟨.polynomial 65, [107, 15, 46], ⟨39, true, (187551/500000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (187551/500000)⟩, ⟨38, true, (60993/200000)⟩, ⟨13, true, (163331/500000)⟩, ⟨249, true, (355921/500000)⟩, ⟨25, true, (190779/1000000)⟩, ⟨167, true, (157171/1000000)⟩, ⟨279, true, (155369/1000000)⟩, ⟨247, false, (60593/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [107, 8, 86], ⟨15, true, (164651/500000)⟩⟩, ⟨.polynomial 67, [105, 16, 48], ⟨239, true, (43941/125000)⟩⟩, ⟨.polynomial 0, [103, 101, 22], ⟨245, true, (18719/50000)⟩⟩, ⟨.polynomial 68, [102, 101, 22], ⟨258, true, (358601/1000000)⟩⟩, ⟨.polynomial 69, [48, 10, 88], ⟨259, true, (14717/40000)⟩⟩, ⟨.polynomial 70, [28, 103, 23], ⟨278, true, (3609/10000)⟩⟩, ⟨.polynomial 71, [104, 21, 23], ⟨289, true, (406807/1000000)⟩⟩, ⟨.polynomial 2, [33, 49, 94], ⟨349, true, (20127/50000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (20127/50000)⟩, ⟨289, true, (406807/1000000)⟩, ⟨278, true, (3609/10000)⟩, ⟨259, true, (14717/40000)⟩, ⟨258, true, (358601/1000000)⟩, ⟨245, true, (18719/50000)⟩, ⟨239, true, (43941/125000)⟩, ⟨15, true, (164651/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [17, 95, 90], ⟨489, true, (322323/1000000)⟩⟩, ⟨.polynomial 73, [95, 37, 14], ⟨156, true, (88271/250000)⟩⟩, ⟨.polynomial 5, [51, 59, 121, 13, 76], ⟨29, true, (57329/500000)⟩⟩, ⟨.polynomial 7, [114, 14, 9, 62, 73], ⟨234, true, (121211/1000000)⟩⟩, ⟨.polynomial 8, [113, 7, 15, 111, 79], ⟨269, true, (145533/1000000)⟩⟩, ⟨.polynomial 9, [122, 108, 14, 110, 92], ⟨358, true, (11129/100000)⟩⟩, ⟨.polynomial 11, [15, 6, 14, 109, 93], ⟨389, true, (97103/500000)⟩⟩, ⟨.polynomial 13, [17, 1, 16, 109, 93], ⟨138, true, (229097/1000000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (229097/1000000)⟩, ⟨389, true, (97103/500000)⟩, ⟨358, true, (11129/100000)⟩, ⟨269, true, (145533/1000000)⟩, ⟨234, true, (121211/1000000)⟩, ⟨29, true, (57329/500000)⟩, ⟨156, true, (88271/250000)⟩, ⟨489, true, (322323/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨138, true, (229097/1000000)⟩, ⟨389, true, (97103/500000)⟩, ⟨358, true, (11129/100000)⟩, ⟨269, true, (145533/1000000)⟩, ⟨234, true, (121211/1000000)⟩, ⟨29, true, (57329/500000)⟩, ⟨156, true, (88271/250000)⟩, ⟨489, true, (322323/1000000)⟩, ⟨289, true, (406807/1000000)⟩, ⟨278, true, (3609/10000)⟩, ⟨258, true, (358601/1000000)⟩, ⟨245, true, (18719/50000)⟩, ⟨15, true, (164651/500000)⟩, ⟨39, true, (187551/500000)⟩, ⟨38, true, (60993/200000)⟩, ⟨13, true, (163331/500000)⟩, ⟨249, true, (355921/500000)⟩, ⟨25, true, (190779/1000000)⟩, ⟨247, false, (60593/100000)⟩, ⟨17, true, (71651/500000)⟩, ⟨379, false, (34951/100000)⟩, ⟨279, false, (205691/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨69, true, (2582/15625)⟩, ⟨16, true, (70331/500000)⟩, ⟨247, true, (371497/1000000)⟩, ⟨378, true, (145803/1000000)⟩, ⟨468, true, (24353/200000)⟩, ⟨469, true, (376963/1000000)⟩, ⟨368, true, (23793/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨24, true, (3043/10000)⟩, ⟨257, true, (29889/250000)⟩, ⟨346, true, (118479/1000000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨39, false, (12818680693/15625000000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1920818571/4000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 29, 30, 32, 37, 40, 41, 43, 47, 48, 49, 57, 60, 62, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [4, 7, 16, 78, 44], ⟨248, true, (25637/200000)⟩⟩, ⟨.polynomial 74, [85, 8, 0, 72, 49], ⟨148, true, (108773/500000)⟩⟩, ⟨.polynomial 75, [17, 77, 14, 81, 45], ⟨14, true, (272529/1000000)⟩⟩, ⟨.polynomial 76, [18, 74, 91, 82, 61], ⟨139, true, (44057/250000)⟩⟩, ⟨.polynomial 17, [30, 69, 13, 74, 25], ⟨478, true, (16557/100000)⟩⟩, ⟨.polynomial 19, [10, 76, 93, 21, 61], ⟨129, true, (1832/15625)⟩⟩, ⟨.polynomial 20, [0, 13, 14, 77, 54], ⟨189, true, (17273/100000)⟩⟩, ⟨.polynomial 21, [23, 72, 15, 77, 46], ⟨279, true, (161879/1000000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (161879/1000000)⟩, ⟨189, true, (17273/100000)⟩, ⟨129, true, (1832/15625)⟩, ⟨478, true, (16557/100000)⟩, ⟨139, true, (44057/250000)⟩, ⟨14, true, (272529/1000000)⟩, ⟨148, true, (108773/500000)⟩, ⟨248, true, (25637/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [7, 21, 15, 102, 24, 22, 53], ⟨34, true, (33697/100000)⟩⟩, ⟨.polynomial 26, [8, 33, 16, 101, 25, 96, 54], ⟨46, true, (13399/100000)⟩⟩, ⟨.polynomial 30, [87, 102, 22, 96, 25, 92, 71], ⟨126, true, (63761/500000)⟩⟩, ⟨.polynomial 31, [22, 87, 93, 90, 94, 88, 62], ⟨456, true, (96441/500000)⟩⟩, ⟨.polynomial 78, [40, 8, 19, 88, 41, 12, 43], ⟨689, true, (191117/1000000)⟩⟩, ⟨.polynomial 33, [84, 99, 7, 47, 29, 89, 62], ⟨369, true, (24279/200000)⟩⟩, ⟨.polynomial 34, [13, 0, 21, 100, 30, 44, 59], ⟨346, true, (5947/40000)⟩⟩, ⟨.polynomial 79, [106, 13, 17, 12, 29, 90, 46], ⟨58, true, (40043/125000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (40043/125000)⟩, ⟨346, true, (5947/40000)⟩, ⟨369, true, (24279/200000)⟩, ⟨689, true, (191117/1000000)⟩, ⟨456, true, (96441/500000)⟩, ⟨126, true, (63761/500000)⟩, ⟨46, true, (13399/100000)⟩, ⟨34, true, (33697/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [33, 88, 28, 42, 109, 90, 63], ⟨47, true, (36257/200000)⟩⟩, ⟨.polynomial 37, [50, 24, 26, 90, 27, 87, 65], ⟨578, true, (15049/125000)⟩⟩, ⟨.polynomial 38, [45, 86, 83, 95, 19, 87, 56], ⟨379, true, (52059/500000)⟩⟩, ⟨.polynomial 39, [51, 86, 35, 108, 24, 93, 75], ⟨257, true, (5023/40000)⟩⟩, ⟨.polynomial 81, [22, 45, 4, 96, 34, 26, 81], ⟨168, true, (44217/250000)⟩⟩, ⟨.polynomial 42, [105, 86, 92, 30, 15, 16, 69], ⟨178, true, (188111/1000000)⟩⟩, ⟨.polynomial 82, [13, 88, 19, 3, 37, 92, 53], ⟨79, true, (24991/200000)⟩⟩, ⟨.polynomial 83, [14, 88, 101, 0, 37, 93, 43], ⟨48, true, (204059/1000000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (204059/1000000)⟩, ⟨79, true, (24991/200000)⟩, ⟨178, true, (188111/1000000)⟩, ⟨168, true, (44217/250000)⟩, ⟨257, true, (5023/40000)⟩, ⟨379, true, (52059/500000)⟩, ⟨578, true, (15049/125000)⟩, ⟨47, true, (36257/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [115, 90, 36, 5, 39, 91, 67], ⟨79, true, (131751/1000000)⟩⟩, ⟨.polynomial 44, [116, 90, 27, 0, 39, 92, 79], ⟨379, true, (54411/500000)⟩⟩, ⟨.polynomial 46, [118, 16, 109], ⟨24, true, (31999/100000)⟩⟩, ⟨.polynomial 47, [117, 17, 12], ⟨34, true, (75133/200000)⟩⟩, ⟨.polynomial 49, [11, 3, 98], ⟨49, true, (101509/250000)⟩⟩, ⟨.polynomial 51, [118, 4, 96], ⟨59, true, (317751/1000000)⟩⟩, ⟨.polynomial 52, [116, 33, 16], ⟨239, true, (44991/125000)⟩⟩, ⟨.polynomial 53, [114, 113, 19], ⟨245, true, (189441/500000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (189441/500000)⟩, ⟨239, true, (44991/125000)⟩, ⟨59, true, (317751/1000000)⟩, ⟨49, true, (101509/250000)⟩, ⟨34, true, (75133/200000)⟩, ⟨24, true, (31999/100000)⟩, ⟨379, true, (54411/500000)⟩, ⟨79, true, (131751/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [12, 24, 99], ⟨259, true, (190227/500000)⟩⟩, ⟨.polynomial 84, [22, 114, 12], ⟨128, true, (39739/100000)⟩⟩, ⟨.polynomial 57, [115, 37, 21], ⟨289, true, (8593/20000)⟩⟩, ⟨.polynomial 58, [30, 105, 100], ⟨489, true, (35157/100000)⟩⟩, ⟨.polynomial 59, [105, 18, 14], ⟨158, true, (401503/1000000)⟩⟩, ⟨.polynomial 85, [19, 104, 102], ⟨589, true, (38299/125000)⟩⟩, ⟨.polynomial 86, [50], ⟨13, true, (164651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [103, 122, 29, 131, 53, 124, 117], ⟨368, true, (12259/100000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (12259/100000)⟩, ⟨13, true, (164651/500000)⟩, ⟨589, true, (38299/125000)⟩, ⟨158, true, (401503/1000000)⟩, ⟨489, true, (35157/100000)⟩, ⟨289, true, (8593/20000)⟩, ⟨128, true, (39739/100000)⟩, ⟨259, true, (190227/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [103, 121, 127, 132, 37, 124, 38], ⟨146, true, (274361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [104, 122, 128, 133, 24, 67, 36], ⟨467, true, (102607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [105, 123, 129, 134, 13, 58, 6], ⟨469, true, (53219/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [106, 124, 130, 135, 13, 10, 5], ⟨569, true, (32167/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [107, 125, 131, 136, 19, 36, 109], ⟨679, true, (112251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [105, 5, 132, 135, 57, 122, 8], ⟨156, true, (187387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [105, 32, 70, 136, 22, 124, 10], ⟨468, true, (27749/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [102, 116, 66, 136, 19, 127, 126], ⟨347, true, (10633/50000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (10633/50000)⟩, ⟨468, true, (27749/200000)⟩, ⟨156, true, (187387/500000)⟩, ⟨679, true, (112251/1000000)⟩, ⟨569, true, (32167/100000)⟩, ⟨469, true, (53219/125000)⟩, ⟨467, true, (102607/500000)⟩, ⟨146, true, (274361/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨347, true, (10633/50000)⟩, ⟨468, true, (27749/200000)⟩, ⟨156, true, (187387/500000)⟩, ⟨679, true, (112251/1000000)⟩, ⟨569, true, (32167/100000)⟩, ⟨469, true, (53219/125000)⟩, ⟨467, true, (102607/500000)⟩, ⟨146, true, (274361/1000000)⟩, ⟨368, true, (12259/100000)⟩, ⟨13, true, (164651/500000)⟩, ⟨158, true, (401503/1000000)⟩, ⟨489, true, (35157/100000)⟩, ⟨289, true, (8593/20000)⟩, ⟨128, true, (39739/100000)⟩, ⟨259, true, (190227/500000)⟩, ⟨245, true, (189441/500000)⟩, ⟨239, true, (44991/125000)⟩, ⟨59, true, (317751/1000000)⟩, ⟨49, true, (101509/250000)⟩, ⟨34, true, (75133/200000)⟩, ⟨24, true, (31999/100000)⟩, ⟨379, true, (54411/500000)⟩, ⟨79, true, (131751/1000000)⟩, ⟨178, true, (188111/1000000)⟩, ⟨257, true, (5023/40000)⟩, ⟨47, true, (36257/200000)⟩, ⟨346, true, (5947/40000)⟩, ⟨369, true, (24279/200000)⟩, ⟨456, true, (96441/500000)⟩, ⟨126, true, (63761/500000)⟩, ⟨279, true, (161879/1000000)⟩, ⟨189, true, (17273/100000)⟩, ⟨129, true, (1832/15625)⟩, ⟨248, true, (25637/200000)⟩, ⟨138, true, (229097/1000000)⟩, ⟨389, true, (97103/500000)⟩, ⟨358, true, (11129/100000)⟩, ⟨269, true, (145533/1000000)⟩, ⟨29, true, (57329/500000)⟩, ⟨278, true, (3609/10000)⟩, ⟨258, true, (358601/1000000)⟩, ⟨15, true, (164651/500000)⟩, ⟨38, true, (60993/200000)⟩, ⟨249, true, (355921/500000)⟩, ⟨247, false, (60593/100000)⟩, ⟨17, true, (71651/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨356, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 31, 33, 34, 36, 37, 40, 41, 42, 47, 48, 49, 50, 51, 53, 57, 58, 60, 62, 64, 66, 67, 70, 71, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [69, 81, 45, 100, 42, 36, 34], ⟨378, true, (155949/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [68, 81, 23, 101, 21, 16, 44], ⟨247, true, (194067/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 82, 24, 102, 105, 96, 39], ⟨267, true, (25133/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 53, 97, 100, 107, 12, 44], ⟨16, true, (19033/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [69, 92, 33, 101, 44, 40, 14], ⟨568, true, (94179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [70, 93, 34, 102, 44, 4, 28], ⟨678, true, (37989/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 94, 35, 103, 18, 41, 37], ⟨689, true, (53447/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [71, 35, 101, 102, 45, 25, 24], ⟨69, true, (22663/125000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (22663/125000)⟩, ⟨689, true, (53447/250000)⟩, ⟨678, true, (37989/200000)⟩, ⟨568, true, (94179/500000)⟩, ⟨16, true, (19033/125000)⟩, ⟨267, true, (25133/250000)⟩, ⟨247, true, (194067/500000)⟩, ⟨378, true, (155949/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 36, 102, 103, 51, 22], ⟨269, true, (73611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [53, 15, 6, 104, 86, 34], ⟨46, false, (53199/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [54, 16, 7, 105, 69, 21, 88], ⟨689, false, (523523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [73, 16, 2, 106, 73], ⟨269, false, (357127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [74, 17, 3, 107, 27, 97], ⟨456, true, (194043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [75, 95, 43, 11, 29, 71], ⟨379, false, (331901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [76, 96, 44, 12, 47, 25], ⟨478, true, (42351/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 95, 36, 64, 24, 56, 114], ⟨17, true, (31461/200000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (31461/200000)⟩, ⟨478, true, (42351/250000)⟩, ⟨379, false, (331901/1000000)⟩, ⟨456, true, (194043/1000000)⟩, ⟨269, false, (357127/1000000)⟩, ⟨689, false, (523523/1000000)⟩, ⟨46, false, (53199/125000)⟩, ⟨269, true, (73611/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [69, 94, 98, 1, 49, 78], ⟨247, false, (603833/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [70, 95, 99, 2, 60, 29], ⟨279, true, (33037/200000)⟩⟩, ⟨.polynomial 61, [38, 82], ⟨25, true, (25077/125000)⟩⟩, ⟨.polynomial 62, [16, 22], ⟨249, true, (719633/1000000)⟩⟩, ⟨.polynomial 63, [121, 16, 108], ⟨13, true, (42283/125000)⟩⟩, ⟨.polynomial 64, [122, 119, 29], ⟨38, true, (30859/100000)⟩⟩, ⟨.polynomial 66, [122, 6, 103], ⟨15, true, (68661/200000)⟩⟩, ⟨.polynomial 67, [120, 14, 50], ⟨239, true, (361617/1000000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (361617/1000000)⟩, ⟨15, true, (68661/200000)⟩, ⟨38, true, (30859/100000)⟩, ⟨13, true, (42283/125000)⟩, ⟨249, true, (719633/1000000)⟩, ⟨25, true, (25077/125000)⟩, ⟨279, true, (33037/200000)⟩, ⟨247, false, (603833/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨239, true, (361617/1000000)⟩, ⟨15, true, (68661/200000)⟩, ⟨38, true, (30859/100000)⟩, ⟨13, true, (42283/125000)⟩, ⟨249, true, (719633/1000000)⟩, ⟨25, true, (25077/125000)⟩, ⟨279, true, (33037/200000)⟩, ⟨247, false, (603833/1000000)⟩, ⟨17, true, (31461/200000)⟩, ⟨478, true, (42351/250000)⟩, ⟨379, false, (331901/1000000)⟩, ⟨456, true, (194043/1000000)⟩, ⟨269, false, (357127/1000000)⟩, ⟨689, false, (523523/1000000)⟩, ⟨46, false, (53199/125000)⟩, ⟨269, true, (73611/500000)⟩, ⟨69, true, (22663/125000)⟩, ⟨689, true, (53447/250000)⟩, ⟨678, true, (37989/200000)⟩, ⟨568, true, (94179/500000)⟩, ⟨16, true, (19033/125000)⟩, ⟨267, true, (25133/250000)⟩, ⟨347, true, (10633/50000)⟩, ⟨468, true, (27749/200000)⟩, ⟨156, true, (187387/500000)⟩, ⟨569, true, (32167/100000)⟩, ⟨469, true, (53219/125000)⟩, ⟨467, true, (102607/500000)⟩, ⟨146, true, (274361/1000000)⟩, ⟨368, true, (12259/100000)⟩, ⟨128, true, (39739/100000)⟩, ⟨34, true, (75133/200000)⟩, ⟨24, true, (31999/100000)⟩, ⟨379, true, (54411/500000)⟩, ⟨257, true, (5023/40000)⟩, ⟨346, true, (5947/40000)⟩, ⟨126, true, (63761/500000)⟩, ⟨129, true, (1832/15625)⟩, ⟨248, true, (25637/200000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨14, false, (374609/500000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 37, 43, 44, 45, 48, 50, 53, 56, 57, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [87, 86, 11], ⟨245, true, (380043/1000000)⟩⟩, ⟨.polynomial 87, [88, 37, 29], ⟨124, true, (494883/1000000)⟩⟩, ⟨.polynomial 88, [89, 23, 29], ⟨247, true, (199373/500000)⟩⟩, ⟨.polynomial 1, [57, 0, 77], ⟨279, false, (384133/1000000)⟩⟩, ⟨.polynomial 68, [90, 89, 23], ⟨258, true, (187179/500000)⟩⟩, ⟨.polynomial 69, [39, 11, 77], ⟨259, true, (4797/12500)⟩⟩, ⟨.polynomial 70, [27, 91, 24], ⟨278, true, (383477/1000000)⟩⟩, ⟨.polynomial 71, [92, 22, 24], ⟨289, true, (45401/100000)⟩⟩]
def state23 : List Endpoint := [⟨289, true, (45401/100000)⟩, ⟨278, true, (383477/1000000)⟩, ⟨259, true, (4797/12500)⟩, ⟨258, true, (187179/500000)⟩, ⟨279, false, (384133/1000000)⟩, ⟨247, true, (199373/500000)⟩, ⟨124, true, (494883/1000000)⟩, ⟨245, true, (380043/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 2, [30, 41, 82], ⟨349, true, (207241/500000)⟩⟩, ⟨.polynomial 72, [18, 83, 79], ⟨489, true, (88851/250000)⟩⟩, ⟨.polynomial 5, [42, 47, 106, 14, 65], ⟨29, true, (7473/62500)⟩⟩, ⟨.polynomial 7, [99, 15, 11, 49, 62], ⟨234, true, (32333/250000)⟩⟩, ⟨.polynomial 8, [99, 6, 16, 98, 68], ⟨269, true, (74359/500000)⟩⟩, ⟨.polynomial 9, [107, 95, 15, 97, 80], ⟨358, true, (11189/100000)⟩⟩, ⟨.polynomial 13, [17, 0, 16, 95, 80], ⟨138, true, (233047/1000000)⟩⟩, ⟨.polynomial 89, [99, 0, 97, 96, 56], ⟨358, true, (55953/500000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (55953/500000)⟩, ⟨138, true, (233047/1000000)⟩, ⟨358, true, (11189/100000)⟩, ⟨269, true, (74359/500000)⟩, ⟨234, true, (32333/250000)⟩, ⟨29, true, (7473/62500)⟩, ⟨489, true, (88851/250000)⟩, ⟨349, true, (207241/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [4, 6, 20, 98, 66], ⟨248, true, (27493/200000)⟩⟩, ⟨.polynomial 74, [15, 7, 0, 92, 71], ⟨148, true, (48919/200000)⟩⟩, ⟨.polynomial 75, [21, 97, 19, 101, 67], ⟨14, true, (14169/50000)⟩⟩, ⟨.polynomial 76, [22, 94, 110, 102, 83], ⟨139, true, (180549/1000000)⟩⟩, ⟨.polynomial 90, [107, 45, 106, 46, 32], ⟨456, true, (194637/1000000)⟩⟩, ⟨.polynomial 17, [18, 91, 14, 95, 17], ⟨478, true, (189379/1000000)⟩⟩, ⟨.polynomial 19, [11, 97, 113, 26, 84], ⟨129, true, (119749/1000000)⟩⟩, ⟨.polynomial 20, [0, 13, 15, 98, 77], ⟨189, true, (193209/1000000)⟩⟩]
def state25 : List Endpoint := [⟨189, true, (193209/1000000)⟩, ⟨129, true, (119749/1000000)⟩, ⟨478, true, (189379/1000000)⟩, ⟨456, true, (194637/1000000)⟩, ⟨139, true, (180549/1000000)⟩, ⟨14, true, (14169/50000)⟩, ⟨148, true, (48919/200000)⟩, ⟨248, true, (27493/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [28, 94, 16, 98, 69], ⟨279, true, (84919/500000)⟩⟩, ⟨.polynomial 26, [8, 41, 15, 120, 29, 115, 76], ⟨46, true, (142601/1000000)⟩⟩, ⟨.polynomial 91, [108, 42, 16, 119, 17, 116, 40], ⟨389, true, (207853/1000000)⟩⟩, ⟨.polynomial 92, [108, 114, 51, 15, 107, 26, 82], ⟨356, true, (76251/500000)⟩⟩, ⟨.polynomial 30, [109, 123, 29, 117, 31, 114, 94], ⟨126, true, (130273/1000000)⟩⟩, ⟨.polynomial 78, [52, 9, 19, 109, 55, 14, 70], ⟨689, true, (218201/1000000)⟩⟩, ⟨.polynomial 33, [105, 119, 7, 65, 34, 110, 85], ⟨369, true, (126703/1000000)⟩⟩, ⟨.polynomial 34, [14, 0, 21, 120, 35, 60, 82], ⟨346, true, (158343/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (158343/1000000)⟩, ⟨369, true, (126703/1000000)⟩, ⟨689, true, (218201/1000000)⟩, ⟨126, true, (130273/1000000)⟩, ⟨356, true, (76251/500000)⟩, ⟨389, true, (207853/1000000)⟩, ⟨46, true, (142601/1000000)⟩, ⟨279, true, (84919/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [126, 14, 16, 13, 34, 111, 73], ⟨58, true, (343591/1000000)⟩⟩, ⟨.polynomial 80, [38, 109, 34, 30, 129, 111, 86], ⟨47, true, (12509/62500)⟩⟩, ⟨.polynomial 37, [68, 24, 27, 111, 29, 108, 88], ⟨578, true, (6571/50000)⟩⟩, ⟨.polynomial 39, [67, 107, 39, 127, 24, 113, 97], ⟨257, true, (16091/125000)⟩⟩, ⟨.polynomial 81, [20, 56, 3, 116, 38, 60, 102], ⟨168, true, (7607/40000)⟩⟩, ⟨.polynomial 93, [119, 24, 20, 6, 125, 63, 50], ⟨234, true, (135319/1000000)⟩⟩, ⟨.polynomial 42, [36, 108, 113, 31, 15, 16, 92], ⟨178, true, (200589/1000000)⟩⟩, ⟨.polynomial 82, [70, 110, 20, 72, 42, 113, 80], ⟨79, true, (134859/1000000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (134859/1000000)⟩, ⟨178, true, (200589/1000000)⟩, ⟨234, true, (135319/1000000)⟩, ⟨168, true, (7607/40000)⟩, ⟨257, true, (16091/125000)⟩, ⟨578, true, (6571/50000)⟩, ⟨47, true, (12509/62500)⟩, ⟨58, true, (343591/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨79, true, (134859/1000000)⟩, ⟨178, true, (200589/1000000)⟩, ⟨234, true, (135319/1000000)⟩, ⟨168, true, (7607/40000)⟩, ⟨257, true, (16091/125000)⟩, ⟨578, true, (6571/50000)⟩, ⟨47, true, (12509/62500)⟩, ⟨346, true, (158343/1000000)⟩, ⟨369, true, (126703/1000000)⟩, ⟨689, true, (218201/1000000)⟩, ⟨126, true, (130273/1000000)⟩, ⟨356, true, (76251/500000)⟩, ⟨389, true, (207853/1000000)⟩, ⟨46, true, (142601/1000000)⟩, ⟨279, true, (84919/500000)⟩, ⟨189, true, (193209/1000000)⟩, ⟨129, true, (119749/1000000)⟩, ⟨478, true, (189379/1000000)⟩, ⟨456, true, (194637/1000000)⟩, ⟨14, true, (14169/50000)⟩, ⟨248, true, (27493/200000)⟩, ⟨358, true, (55953/500000)⟩, ⟨138, true, (233047/1000000)⟩, ⟨269, true, (74359/500000)⟩, ⟨29, true, (7473/62500)⟩, ⟨278, true, (383477/1000000)⟩, ⟨258, true, (187179/500000)⟩, ⟨279, false, (384133/1000000)⟩, ⟨247, true, (199373/500000)⟩, ⟨124, true, (494883/1000000)⟩, ⟨15, true, (68661/200000)⟩, ⟨38, true, (30859/100000)⟩, ⟨13, true, (42283/125000)⟩, ⟨249, true, (719633/1000000)⟩, ⟨247, false, (603833/1000000)⟩, ⟨17, true, (31461/200000)⟩, ⟨379, false, (331901/1000000)⟩, ⟨146, true, (274361/1000000)⟩, ⟨128, true, (39739/100000)⟩, ⟨34, true, (75133/200000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨58, false, (849295174281/1000000000000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 29, 33, 35, 36, 37, 38, 41, 42, 43, 44, 47, 48, 50, 68, 70, 71, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [39, 70, 82, 0, 31, 74, 36], ⟨48, true, (229519/1000000)⟩⟩, ⟨.polynomial 83, [40, 71, 83, 1, 32, 75, 65], ⟨379, true, (109971/1000000)⟩⟩, ⟨.polynomial 43, [96, 73, 32, 0, 34, 74, 52], ⟨79, true, (68501/500000)⟩⟩, ⟨.polynomial 44, [97, 73, 24, 0, 34, 75, 64], ⟨379, true, (110007/1000000)⟩⟩, ⟨.polynomial 94, [33, 74, 42, 78, 24, 75, 31], ⟨148, true, (249303/1000000)⟩⟩, ⟨.polynomial 46, [100, 18, 92], ⟨24, true, (328601/1000000)⟩⟩, ⟨.polynomial 47, [99, 19, 13], ⟨34, true, (49243/125000)⟩⟩, ⟨.polynomial 49, [13, 4, 81], ⟨49, true, (215073/500000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (215073/500000)⟩, ⟨34, true, (49243/125000)⟩, ⟨24, true, (328601/1000000)⟩, ⟨148, true, (249303/1000000)⟩, ⟨379, true, (110007/1000000)⟩, ⟨79, true, (68501/500000)⟩, ⟨379, true, (109971/1000000)⟩, ⟨48, true, (229519/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [100, 5, 80], ⟨59, true, (161501/500000)⟩⟩, ⟨.polynomial 53, [96, 95, 27], ⟨245, true, (380637/1000000)⟩⟩, ⟨.polynomial 95, [97, 20, 47], ⟨124, true, (248817/500000)⟩⟩, ⟨.polynomial 56, [15, 25, 83], ⟨259, true, (195783/500000)⟩⟩, ⟨.polynomial 84, [22, 97, 15], ⟨128, true, (51681/125000)⟩⟩, ⟨.polynomial 57, [98, 36, 22], ⟨289, true, (459919/1000000)⟩⟩, ⟨.polynomial 58, [31, 88, 84], ⟨489, true, (375379/1000000)⟩⟩, ⟨.polynomial 59, [88, 20, 16], ⟨158, true, (425009/1000000)⟩⟩]
def state29 : List Endpoint := [⟨158, true, (425009/1000000)⟩, ⟨489, true, (375379/1000000)⟩, ⟨289, true, (459919/1000000)⟩, ⟨128, true, (51681/125000)⟩, ⟨259, true, (195783/500000)⟩, ⟨124, true, (248817/500000)⟩, ⟨245, true, (380637/1000000)⟩, ⟨59, true, (161501/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [21, 88, 86], ⟨589, true, (15871/50000)⟩⟩, ⟨.polynomial 86, [47], ⟨13, true, (68661/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 105, 31, 113, 49, 106, 100], ⟨368, true, (15387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 104, 109, 114, 38, 8, 14], ⟨146, true, (37477/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 105, 110, 115, 26, 48, 37], ⟨467, true, (228753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [89, 106, 111, 116, 13, 54, 6], ⟨469, true, (1787/4000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [90, 107, 112, 117, 13, 10, 5], ⟨569, true, (2073/6250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [91, 108, 113, 118, 20, 37, 93], ⟨679, true, (57307/500000)⟩⟩]
def state30 : List Endpoint := [⟨679, true, (57307/500000)⟩, ⟨569, true, (2073/6250)⟩, ⟨469, true, (1787/4000)⟩, ⟨467, true, (228753/1000000)⟩, ⟨146, true, (37477/125000)⟩, ⟨368, true, (15387/125000)⟩, ⟨13, true, (68661/200000)⟩, ⟨589, true, (15871/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 5, 114, 117, 54, 105, 8], ⟨156, true, (38803/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [87, 98, 60, 117, 18, 109, 108], ⟨347, true, (215281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [88, 99, 61, 118, 57, 47, 48], ⟨378, true, (78737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [87, 99, 24, 119, 122, 113, 50], ⟨267, true, (25247/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [87, 39, 114, 117, 124, 10, 58], ⟨16, true, (2434/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [87, 109, 39, 118, 55, 50, 13], ⟨568, true, (194427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [88, 110, 40, 119, 55, 3, 31], ⟨678, true, (196059/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 111, 41, 120, 17, 43, 46], ⟨689, true, (23439/100000)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (23439/100000)⟩, ⟨678, true, (196059/1000000)⟩, ⟨568, true, (194427/1000000)⟩, ⟨16, true, (2434/15625)⟩, ⟨267, true, (25247/250000)⟩, ⟨378, true, (78737/500000)⟩, ⟨347, true, (215281/1000000)⟩, ⟨156, true, (38803/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨689, true, (23439/100000)⟩, ⟨678, true, (196059/1000000)⟩, ⟨568, true, (194427/1000000)⟩, ⟨16, true, (2434/15625)⟩, ⟨267, true, (25247/250000)⟩, ⟨347, true, (215281/1000000)⟩, ⟨156, true, (38803/100000)⟩, ⟨679, true, (57307/500000)⟩, ⟨569, true, (2073/6250)⟩, ⟨469, true, (1787/4000)⟩, ⟨467, true, (228753/1000000)⟩, ⟨146, true, (37477/125000)⟩, ⟨368, true, (15387/125000)⟩, ⟨13, true, (68661/200000)⟩, ⟨489, true, (375379/1000000)⟩, ⟨289, true, (459919/1000000)⟩, ⟨128, true, (51681/125000)⟩, ⟨259, true, (195783/500000)⟩, ⟨124, true, (248817/500000)⟩, ⟨245, true, (380637/1000000)⟩, ⟨59, true, (161501/500000)⟩, ⟨49, true, (215073/500000)⟩, ⟨34, true, (49243/125000)⟩, ⟨24, true, (328601/1000000)⟩, ⟨379, true, (110007/1000000)⟩, ⟨48, true, (229519/1000000)⟩, ⟨234, true, (135319/1000000)⟩, ⟨257, true, (16091/125000)⟩, ⟨47, true, (12509/62500)⟩, ⟨346, true, (158343/1000000)⟩, ⟨369, true, (126703/1000000)⟩, ⟨126, true, (130273/1000000)⟩, ⟨129, true, (119749/1000000)⟩, ⟨478, true, (189379/1000000)⟩, ⟨456, true, (194637/1000000)⟩, ⟨248, true, (27493/200000)⟩, ⟨29, true, (7473/62500)⟩, ⟨15, true, (68661/200000)⟩, ⟨249, true, (719633/1000000)⟩, ⟨247, false, (603833/1000000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 34, 36, 38, 39, 40, 42, 48, 49, 50, 52, 56, 62, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [57, 34, 85, 86, 36, 21, 20], ⟨69, true, (188847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 35, 86, 87, 39, 18], ⟨269, true, (14977/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [41, 12, 6, 88, 70, 30], ⟨46, false, (105337/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [42, 13, 7, 89, 55, 17, 72], ⟨689, false, (51739/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [59, 13, 2, 90, 59], ⟨269, false, (336129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [60, 14, 3, 91, 24, 81], ⟨456, true, (204021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 77, 30, 49, 19, 43, 96], ⟨17, true, (40379/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [53, 76, 80, 40, 42, 62], ⟨247, false, (60249/100000)⟩⟩]
def state32 : List Endpoint := [⟨247, false, (60249/100000)⟩, ⟨17, true, (40379/250000)⟩, ⟨456, true, (204021/1000000)⟩, ⟨269, false, (336129/1000000)⟩, ⟨689, false, (51739/100000)⟩, ⟨46, false, (105337/250000)⟩, ⟨269, true, (14977/100000)⟩, ⟨69, true, (188847/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [54, 77, 81, 41, 26, 24, 40], ⟨127, true, (108467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [55, 78, 82, 42, 47, 24], ⟨279, true, (170693/1000000)⟩⟩, ⟨.polynomial 62, [14, 17], ⟨249, true, (180613/250000)⟩⟩, ⟨.polynomial 64, [103, 100, 23], ⟨38, true, (38637/125000)⟩⟩, ⟨.polynomial 65, [104, 11, 42], ⟨39, true, (8171/20000)⟩⟩, ⟨.polynomial 66, [104, 6, 85], ⟨15, true, (86879/250000)⟩⟩, ⟨.polynomial 0, [100, 99, 8], ⟨245, true, (390021/1000000)⟩⟩, ⟨.polynomial 87, [101, 46, 26], ⟨124, true, (523089/1000000)⟩⟩]
def state33 : List Endpoint := [⟨124, true, (523089/1000000)⟩, ⟨245, true, (390021/1000000)⟩, ⟨15, true, (86879/250000)⟩, ⟨39, true, (8171/20000)⟩, ⟨38, true, (38637/125000)⟩, ⟨249, true, (180613/250000)⟩, ⟨279, true, (170693/1000000)⟩, ⟨127, true, (108467/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [102, 20, 26], ⟨247, true, (422741/1000000)⟩⟩, ⟨.polynomial 1, [72, 0, 90], ⟨279, false, (180069/500000)⟩⟩, ⟨.polynomial 96, [45, 9, 90], ⟨125, true, (219331/500000)⟩⟩, ⟨.polynomial 68, [104, 103, 21], ⟨258, true, (380427/1000000)⟩⟩, ⟨.polynomial 69, [47, 10, 91], ⟨259, true, (392421/1000000)⟩⟩, ⟨.polynomial 70, [25, 105, 22], ⟨278, true, (390047/1000000)⟩⟩, ⟨.polynomial 71, [106, 20, 22], ⟨289, true, (11929/25000)⟩⟩, ⟨.polynomial 2, [28, 47, 96], ⟨349, true, (26143/62500)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (26143/62500)⟩, ⟨289, true, (11929/25000)⟩, ⟨278, true, (390047/1000000)⟩, ⟨259, true, (392421/1000000)⟩, ⟨258, true, (380427/1000000)⟩, ⟨125, true, (219331/500000)⟩, ⟨279, false, (180069/500000)⟩, ⟨247, true, (422741/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 97, [47, 5, 119, 9, 80], ⟨25, true, (103271/500000)⟩⟩, ⟨.polynomial 5, [48, 57, 120, 14, 81], ⟨29, true, (24393/200000)⟩⟩, ⟨.polynomial 8, [112, 5, 15, 111, 83], ⟨269, true, (30053/200000)⟩⟩, ⟨.polynomial 9, [120, 108, 15, 110, 93], ⟨358, true, (55987/500000)⟩⟩, ⟨.polynomial 13, [41, 0, 16, 108, 93], ⟨138, true, (117021/500000)⟩⟩, ⟨.polynomial 89, [112, 0, 110, 109, 71], ⟨358, true, (112091/1000000)⟩⟩, ⟨.polynomial 14, [56, 44, 19, 111, 81], ⟨248, true, (71833/500000)⟩⟩, ⟨.polynomial 74, [15, 45, 0, 105, 86], ⟨148, true, (53989/200000)⟩⟩]
def state35 : List Endpoint := [⟨148, true, (53989/200000)⟩, ⟨248, true, (71833/500000)⟩, ⟨358, true, (112091/1000000)⟩, ⟨138, true, (117021/500000)⟩, ⟨358, true, (55987/500000)⟩, ⟨269, true, (30053/200000)⟩, ⟨29, true, (24393/200000)⟩, ⟨25, true, (103271/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [45, 110, 18, 114, 82], ⟨14, true, (287143/1000000)⟩⟩, ⟨.polynomial 90, [119, 41, 118, 42, 28], ⟨456, true, (1723/8000)⟩⟩, ⟨.polynomial 17, [17, 103, 12, 107, 16], ⟨478, true, (209889/1000000)⟩⟩, ⟨.polynomial 19, [9, 109, 125, 24, 97], ⟨129, true, (120861/1000000)⟩⟩, ⟨.polynomial 98, [23, 110, 126, 12, 98], ⟨139, true, (1141/6250)⟩⟩, ⟨.polynomial 20, [1, 51, 14, 111, 92], ⟨189, true, (203791/1000000)⟩⟩, ⟨.polynomial 21, [27, 107, 15, 111, 84], ⟨279, true, (43399/250000)⟩⟩, ⟨.polynomial 26, [8, 38, 53, 133, 28, 128, 91], ⟨46, true, (73771/500000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (73771/500000)⟩, ⟨279, true, (43399/250000)⟩, ⟨189, true, (203791/1000000)⟩, ⟨139, true, (1141/6250)⟩, ⟨129, true, (120861/1000000)⟩, ⟨478, true, (209889/1000000)⟩, ⟨456, true, (1723/8000)⟩, ⟨14, true, (287143/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨46, true, (73771/500000)⟩, ⟨279, true, (43399/250000)⟩, ⟨189, true, (203791/1000000)⟩, ⟨139, true, (1141/6250)⟩, ⟨129, true, (120861/1000000)⟩, ⟨478, true, (209889/1000000)⟩, ⟨456, true, (1723/8000)⟩, ⟨14, true, (287143/1000000)⟩, ⟨148, true, (53989/200000)⟩, ⟨248, true, (71833/500000)⟩, ⟨358, true, (112091/1000000)⟩, ⟨138, true, (117021/500000)⟩, ⟨269, true, (30053/200000)⟩, ⟨29, true, (24393/200000)⟩, ⟨25, true, (103271/500000)⟩, ⟨349, true, (26143/62500)⟩, ⟨278, true, (390047/1000000)⟩, ⟨258, true, (380427/1000000)⟩, ⟨279, false, (180069/500000)⟩, ⟨247, true, (422741/1000000)⟩, ⟨124, true, (523089/1000000)⟩, ⟨245, true, (390021/1000000)⟩, ⟨15, true, (86879/250000)⟩, ⟨38, true, (38637/125000)⟩, ⟨249, true, (180613/250000)⟩, ⟨247, false, (60249/100000)⟩, ⟨17, true, (40379/250000)⟩, ⟨689, false, (51739/100000)⟩, ⟨46, false, (105337/250000)⟩, ⟨69, true, (188847/1000000)⟩, ⟨689, true, (23439/100000)⟩, ⟨16, true, (2434/15625)⟩, ⟨156, true, (38803/100000)⟩, ⟨469, true, (1787/4000)⟩, ⟨146, true, (37477/125000)⟩, ⟨368, true, (15387/125000)⟩, ⟨13, true, (68661/200000)⟩, ⟨489, true, (375379/1000000)⟩, ⟨128, true, (51681/125000)⟩, ⟨49, true, (215073/500000)⟩, ⟨34, true, (49243/125000)⟩, ⟨24, true, (328601/1000000)⟩, ⟨379, true, (110007/1000000)⟩, ⟨48, true, (229519/1000000)⟩, ⟨234, true, (135319/1000000)⟩, ⟨257, true, (16091/125000)⟩, ⟨346, true, (158343/1000000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 28, 29, 32, 33, 36, 37, 39, 40, 43, 46, 49, 51, 52, 53, 54, 56, 61, 62, 63, 64, 65, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 91, [88, 29, 37, 99, 15, 96, 28], ⟨389, true, (10843/50000)⟩⟩, ⟨.polynomial 92, [88, 94, 33, 45, 87, 22, 64], ⟨356, true, (158187/1000000)⟩⟩, ⟨.polynomial 30, [89, 103, 24, 97, 38, 94, 74], ⟨126, true, (131267/1000000)⟩⟩, ⟨.polynomial 99, [46, 6, 40, 39, 42, 14, 52], ⟨89, true, (2353/6250)⟩⟩, ⟨.polynomial 33, [85, 99, 8, 50, 28, 90, 67], ⟨369, true, (12853/100000)⟩⟩, ⟨.polynomial 34, [14, 0, 42, 100, 29, 40, 64], ⟨346, true, (20309/125000)⟩⟩, ⟨.polynomial 79, [106, 14, 16, 13, 29, 91, 55], ⟨58, true, (4539/12500)⟩⟩, ⟨.polynomial 80, [21, 89, 29, 26, 109, 91, 68], ⟨47, true, (213027/1000000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (213027/1000000)⟩, ⟨58, true, (4539/12500)⟩, ⟨346, true, (20309/125000)⟩, ⟨369, true, (12853/100000)⟩, ⟨89, true, (2353/6250)⟩, ⟨126, true, (131267/1000000)⟩, ⟨356, true, (158187/1000000)⟩, ⟨389, true, (10843/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [53, 45, 24, 91, 25, 88, 70], ⟨578, true, (136977/1000000)⟩⟩, ⟨.polynomial 39, [50, 87, 33, 107, 22, 93, 78], ⟨257, true, (16283/125000)⟩⟩, ⟨.polynomial 81, [20, 41, 3, 96, 33, 42, 82], ⟨168, true, (12357/62500)⟩⟩, ⟨.polynomial 93, [99, 23, 20, 6, 105, 44, 38], ⟨234, true, (143001/1000000)⟩⟩, ⟨.polynomial 42, [32, 88, 93, 28, 16, 17, 74], ⟨178, true, (208747/1000000)⟩⟩, ⟨.polynomial 82, [53, 90, 20, 55, 49, 93, 62], ⟨79, true, (69453/500000)⟩⟩, ⟨.polynomial 83, [54, 90, 102, 0, 37, 94, 84], ⟨379, true, (28259/250000)⟩⟩, ⟨.polynomial 43, [115, 92, 37, 0, 51, 93, 72], ⟨79, true, (139309/1000000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (139309/1000000)⟩, ⟨379, true, (28259/250000)⟩, ⟨79, true, (69453/500000)⟩, ⟨178, true, (208747/1000000)⟩, ⟨234, true, (143001/1000000)⟩, ⟨168, true, (12357/62500)⟩, ⟨257, true, (16283/125000)⟩, ⟨578, true, (136977/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 94, [36, 92, 54, 96, 25, 93, 34], ⟨148, true, (55789/200000)⟩⟩, ⟨.polynomial 46, [118, 17, 110], ⟨24, true, (166771/500000)⟩⟩, ⟨.polynomial 47, [117, 18, 12], ⟨34, true, (201507/500000)⟩⟩, ⟨.polynomial 49, [11, 3, 99], ⟨49, true, (55667/125000)⟩⟩, ⟨.polynomial 51, [118, 4, 98], ⟨59, true, (325309/1000000)⟩⟩, ⟨.polynomial 53, [114, 113, 27], ⟨245, true, (3211/8000)⟩⟩, ⟨.polynomial 95, [115, 19, 56], ⟨124, true, (524083/1000000)⟩⟩, ⟨.polynomial 56, [13, 24, 101], ⟨259, true, (19843/50000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (19843/50000)⟩, ⟨124, true, (524083/1000000)⟩, ⟨245, true, (3211/8000)⟩, ⟨59, true, (325309/1000000)⟩, ⟨49, true, (55667/125000)⟩, ⟨34, true, (201507/500000)⟩, ⟨24, true, (166771/500000)⟩, ⟨148, true, (55789/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 84, [21, 115, 13], ⟨128, true, (421979/1000000)⟩⟩, ⟨.polynomial 57, [116, 37, 55], ⟨289, true, (95531/200000)⟩⟩, ⟨.polynomial 58, [31, 106, 102], ⟨489, true, (395889/1000000)⟩⟩, ⟨.polynomial 59, [106, 18, 14], ⟨158, true, (109681/250000)⟩⟩, ⟨.polynomial 85, [19, 106, 104], ⟨589, true, (322977/1000000)⟩⟩, ⟨.polynomial 86, [51], ⟨13, true, (86879/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [105, 123, 30, 131, 53, 124, 118], ⟨368, true, (61583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [105, 122, 127, 132, 38, 8, 14], ⟨146, true, (162129/500000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (162129/500000)⟩, ⟨368, true, (61583/500000)⟩, ⟨13, true, (86879/250000)⟩, ⟨589, true, (322977/1000000)⟩, ⟨158, true, (109681/250000)⟩, ⟨489, true, (395889/1000000)⟩, ⟨289, true, (95531/200000)⟩, ⟨128, true, (421979/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (162129/500000)⟩, ⟨368, true, (61583/500000)⟩, ⟨13, true, (86879/250000)⟩, ⟨589, true, (322977/1000000)⟩, ⟨158, true, (109681/250000)⟩, ⟨489, true, (395889/1000000)⟩, ⟨289, true, (95531/200000)⟩, ⟨128, true, (421979/1000000)⟩, ⟨259, true, (19843/50000)⟩, ⟨124, true, (524083/1000000)⟩, ⟨245, true, (3211/8000)⟩, ⟨59, true, (325309/1000000)⟩, ⟨49, true, (55667/125000)⟩, ⟨34, true, (201507/500000)⟩, ⟨24, true, (166771/500000)⟩, ⟨79, true, (139309/1000000)⟩, ⟨379, true, (28259/250000)⟩, ⟨178, true, (208747/1000000)⟩, ⟨234, true, (143001/1000000)⟩, ⟨257, true, (16283/125000)⟩, ⟨47, true, (213027/1000000)⟩, ⟨346, true, (20309/125000)⟩, ⟨89, true, (2353/6250)⟩, ⟨126, true, (131267/1000000)⟩, ⟨356, true, (158187/1000000)⟩, ⟨389, true, (10843/50000)⟩, ⟨279, true, (43399/250000)⟩, ⟨189, true, (203791/1000000)⟩, ⟨129, true, (120861/1000000)⟩, ⟨478, true, (209889/1000000)⟩, ⟨456, true, (1723/8000)⟩, ⟨248, true, (71833/500000)⟩, ⟨358, true, (112091/1000000)⟩, ⟨138, true, (117021/500000)⟩, ⟨269, true, (30053/200000)⟩, ⟨29, true, (24393/200000)⟩, ⟨278, true, (390047/1000000)⟩, ⟨247, true, (422741/1000000)⟩, ⟨15, true, (86879/250000)⟩, ⟨38, true, (38637/125000)⟩, ⟨249, true, (180613/250000)⟩, ⟨247, false, (60249/100000)⟩, ⟨17, true, (40379/250000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 24, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 41, 42, 43, 44, 45, 48, 51, 54, 55, 56, 57, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 86, 91, 96, 20, 37, 29], ⟨467, true, (124261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [71, 87, 92, 97, 13, 41, 6], ⟨469, true, (57893/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [72, 88, 93, 98, 13, 10, 5], ⟨569, true, (336609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 89, 94, 99, 18, 29, 75], ⟨679, true, (57849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [71, 5, 95, 98, 42, 86, 8], ⟨156, true, (393119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [69, 80, 47, 98, 44, 37, 38], ⟨378, true, (78911/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 80, 21, 99, 102, 93, 40], ⟨267, true, (10121/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 31, 94, 97, 104, 9, 45], ⟨16, true, (4901/31250)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (4901/31250)⟩, ⟨267, true, (10121/100000)⟩, ⟨378, true, (78911/500000)⟩, ⟨156, true, (393119/1000000)⟩, ⟨679, true, (57849/500000)⟩, ⟨569, true, (336609/1000000)⟩, ⟨469, true, (57893/125000)⟩, ⟨467, true, (124261/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 89, 31, 98, 44, 2, 25], ⟨678, true, (198419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 90, 32, 99, 15, 34, 36], ⟨689, true, (245701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 40, 97, 98, 45, 22, 21], ⟨69, true, (192957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 41, 98, 99, 51, 19], ⟨269, true, (150863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [53, 11, 5, 100, 67, 17, 84], ⟨689, false, (128171/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [71, 11, 1, 101, 71], ⟨269, false, (63947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [72, 12, 2, 102, 24, 93], ⟨456, true, (6941/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 89, 31, 61, 17, 53, 107], ⟨17, true, (40927/250000)⟩⟩]
def state42 : List Endpoint := [⟨17, true, (40927/250000)⟩, ⟨456, true, (6941/31250)⟩, ⟨269, false, (63947/200000)⟩, ⟨689, false, (128171/250000)⟩, ⟨269, true, (150863/1000000)⟩, ⟨69, true, (192957/1000000)⟩, ⟨689, true, (245701/1000000)⟩, ⟨678, true, (198419/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [65, 88, 92, 45, 47, 74], ⟨247, false, (75199/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 89, 93, 46, 26, 24, 45], ⟨127, true, (111393/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [67, 90, 94, 47, 58, 24], ⟨279, true, (173667/1000000)⟩⟩, ⟨.polynomial 62, [12, 15], ⟨249, true, (361879/500000)⟩⟩, ⟨.polynomial 64, [114, 111, 21], ⟨38, true, (154583/500000)⟩⟩, ⟨.polynomial 66, [114, 5, 96], ⟨15, true, (87427/250000)⟩⟩, ⟨.polynomial 0, [110, 109, 7], ⟨245, true, (25507/62500)⟩⟩, ⟨.polynomial 87, [111, 46, 23], ⟨124, true, (21941/40000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (21941/40000)⟩, ⟨245, true, (25507/62500)⟩, ⟨15, true, (87427/250000)⟩, ⟨38, true, (154583/500000)⟩, ⟨249, true, (361879/500000)⟩, ⟨279, true, (173667/1000000)⟩, ⟨127, true, (111393/500000)⟩, ⟨247, false, (75199/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨124, true, (21941/40000)⟩, ⟨245, true, (25507/62500)⟩, ⟨15, true, (87427/250000)⟩, ⟨38, true, (154583/500000)⟩, ⟨249, true, (361879/500000)⟩, ⟨279, true, (173667/1000000)⟩, ⟨127, true, (111393/500000)⟩, ⟨247, false, (75199/125000)⟩, ⟨17, true, (40927/250000)⟩, ⟨269, false, (63947/200000)⟩, ⟨689, false, (128171/250000)⟩, ⟨269, true, (150863/1000000)⟩, ⟨69, true, (192957/1000000)⟩, ⟨689, true, (245701/1000000)⟩, ⟨678, true, (198419/1000000)⟩, ⟨16, true, (4901/31250)⟩, ⟨267, true, (10121/100000)⟩, ⟨156, true, (393119/1000000)⟩, ⟨569, true, (336609/1000000)⟩, ⟨469, true, (57893/125000)⟩, ⟨467, true, (124261/500000)⟩, ⟨146, true, (162129/500000)⟩, ⟨368, true, (61583/500000)⟩, ⟨13, true, (86879/250000)⟩, ⟨489, true, (395889/1000000)⟩, ⟨128, true, (421979/1000000)⟩, ⟨34, true, (201507/500000)⟩, ⟨24, true, (166771/500000)⟩, ⟨379, true, (28259/250000)⟩, ⟨234, true, (143001/1000000)⟩, ⟨257, true, (16283/125000)⟩, ⟨346, true, (20309/125000)⟩, ⟨89, true, (2353/6250)⟩, ⟨129, true, (120861/1000000)⟩, ⟨358, true, (112091/1000000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 29, 31, 37, 38, 40, 42, 43, 45, 46, 52, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 88, [80, 16, 20], ⟨247, true, (110683/250000)⟩⟩, ⟨.polynomial 1, [51, 0, 69], ⟨279, false, (340147/1000000)⟩⟩, ⟨.polynomial 96, [32, 8, 69], ⟨125, true, (8921/20000)⟩⟩, ⟨.polynomial 69, [33, 8, 69], ⟨259, true, (396931/1000000)⟩⟩, ⟨.polynomial 70, [20, 82, 18], ⟨278, true, (392629/1000000)⟩⟩, ⟨.polynomial 71, [83, 16, 18], ⟨289, true, (122391/250000)⟩⟩, ⟨.polynomial 97, [33, 3, 95, 7, 57], ⟨25, true, (21377/100000)⟩⟩, ⟨.polynomial 5, [34, 40, 96, 11, 58], ⟨29, true, (61603/500000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (61603/500000)⟩, ⟨25, true, (21377/100000)⟩, ⟨289, true, (122391/250000)⟩, ⟨278, true, (392629/1000000)⟩, ⟨259, true, (396931/1000000)⟩, ⟨125, true, (8921/20000)⟩, ⟨279, false, (340147/1000000)⟩, ⟨247, true, (110683/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 100, [8, 87, 88, 5, 60], ⟨126, true, (134051/1000000)⟩⟩, ⟨.polynomial 8, [89, 5, 13, 88, 61], ⟨269, true, (151049/1000000)⟩⟩, ⟨.polynomial 13, [33, 44, 13, 84, 70], ⟨138, true, (58669/250000)⟩⟩, ⟨.polynomial 89, [88, 0, 86, 85, 48], ⟨358, true, (112209/1000000)⟩⟩, ⟨.polynomial 14, [41, 36, 16, 87, 58], ⟨248, true, (150897/1000000)⟩⟩, ⟨.polynomial 74, [13, 37, 0, 82, 63], ⟨148, true, (147997/500000)⟩⟩, ⟨.polynomial 75, [37, 86, 16, 90, 59], ⟨14, true, (144807/500000)⟩⟩, ⟨.polynomial 90, [95, 33, 94, 34, 24], ⟨456, true, (11631/50000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (11631/50000)⟩, ⟨14, true, (144807/500000)⟩, ⟨148, true, (147997/500000)⟩, ⟨248, true, (150897/1000000)⟩, ⟨358, true, (112209/1000000)⟩, ⟨138, true, (58669/250000)⟩, ⟨269, true, (151049/1000000)⟩, ⟨126, true, (134051/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 101, [15, 83, 46, 86, 64], ⟨457, true, (19181/200000)⟩⟩, ⟨.polynomial 17, [16, 81, 12, 85, 15], ⟨478, true, (228397/1000000)⟩⟩, ⟨.polynomial 102, [48, 82, 13, 84, 16], ⟨578, true, (35741/250000)⟩⟩, ⟨.polynomial 18, [22, 43, 51, 94, 77], ⟨389, true, (56809/250000)⟩⟩, ⟨.polynomial 19, [12, 89, 104, 24, 77], ⟨129, true, (121419/1000000)⟩⟩, ⟨.polynomial 20, [0, 45, 15, 90, 71], ⟨189, true, (26353/125000)⟩⟩, ⟨.polynomial 21, [26, 86, 16, 90, 63], ⟨279, true, (8779/50000)⟩⟩, ⟨.polynomial 26, [10, 35, 47, 111, 27, 106, 70], ⟨46, true, (1217/8000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (1217/8000)⟩, ⟨279, true, (8779/50000)⟩, ⟨189, true, (26353/125000)⟩, ⟨129, true, (121419/1000000)⟩, ⟨389, true, (56809/250000)⟩, ⟨578, true, (35741/250000)⟩, ⟨478, true, (228397/1000000)⟩, ⟨457, true, (19181/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 92, [98, 104, 41, 53, 97, 25, 75], ⟨356, true, (164359/1000000)⟩⟩, ⟨.polynomial 33, [94, 107, 4, 56, 29, 98, 76], ⟨369, true, (2021/15625)⟩⟩, ⟨.polynomial 34, [13, 0, 50, 108, 30, 48, 73], ⟨346, true, (166093/1000000)⟩⟩, ⟨.polynomial 79, [114, 13, 15, 12, 30, 99, 64], ⟨58, true, (382769/1000000)⟩⟩, ⟨.polynomial 80, [21, 98, 30, 27, 117, 11, 77], ⟨47, true, (223827/1000000)⟩⟩, ⟨.polynomial 39, [56, 95, 33, 114, 21, 12, 86], ⟨257, true, (131523/1000000)⟩⟩, ⟨.polynomial 81, [18, 45, 2, 103, 33, 47, 90], ⟨168, true, (201829/1000000)⟩⟩, ⟨.polynomial 93, [106, 21, 18, 5, 112, 50, 41], ⟨234, true, (149483/1000000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (149483/1000000)⟩, ⟨168, true, (201829/1000000)⟩, ⟨257, true, (131523/1000000)⟩, ⟨47, true, (223827/1000000)⟩, ⟨58, true, (382769/1000000)⟩, ⟨346, true, (166093/1000000)⟩, ⟨369, true, (2021/15625)⟩, ⟨356, true, (164359/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [32, 96, 101, 27, 11, 14, 82], ⟨178, true, (21497/100000)⟩⟩, ⟨.polynomial 82, [59, 98, 18, 61, 56, 101, 70], ⟨79, true, (142213/1000000)⟩⟩, ⟨.polynomial 83, [60, 98, 109, 0, 37, 102, 92], ⟨379, true, (114707/1000000)⟩⟩, ⟨.polynomial 94, [35, 99, 60, 103, 22, 100, 33], ⟨148, true, (306603/1000000)⟩⟩, ⟨.polynomial 103, [62, 14, 21, 16, 59, 60, 73], ⟨89, true, (79987/200000)⟩⟩, ⟨.polynomial 46, [125, 13, 117], ⟨24, true, (541/1600)⟩⟩, ⟨.polynomial 47, [124, 14, 11], ⟨34, true, (205609/500000)⟩⟩, ⟨.polynomial 49, [10, 5, 107], ⟨49, true, (2869/6250)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (2869/6250)⟩, ⟨34, true, (205609/500000)⟩, ⟨24, true, (541/1600)⟩, ⟨89, true, (79987/200000)⟩, ⟨148, true, (306603/1000000)⟩, ⟨379, true, (114707/1000000)⟩, ⟨79, true, (142213/1000000)⟩, ⟨178, true, (21497/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨49, true, (2869/6250)⟩, ⟨34, true, (205609/500000)⟩, ⟨24, true, (541/1600)⟩, ⟨89, true, (79987/200000)⟩, ⟨148, true, (306603/1000000)⟩, ⟨379, true, (114707/1000000)⟩, ⟨79, true, (142213/1000000)⟩, ⟨178, true, (21497/100000)⟩, ⟨234, true, (149483/1000000)⟩, ⟨168, true, (201829/1000000)⟩, ⟨257, true, (131523/1000000)⟩, ⟨47, true, (223827/1000000)⟩, ⟨346, true, (166093/1000000)⟩, ⟨369, true, (2021/15625)⟩, ⟨356, true, (164359/1000000)⟩, ⟨46, true, (1217/8000)⟩, ⟨279, true, (8779/50000)⟩, ⟨189, true, (26353/125000)⟩, ⟨129, true, (121419/1000000)⟩, ⟨389, true, (56809/250000)⟩, ⟨578, true, (35741/250000)⟩, ⟨478, true, (228397/1000000)⟩, ⟨457, true, (19181/200000)⟩, ⟨456, true, (11631/50000)⟩, ⟨14, true, (144807/500000)⟩, ⟨248, true, (150897/1000000)⟩, ⟨358, true, (112209/1000000)⟩, ⟨138, true, (58669/250000)⟩, ⟨269, true, (151049/1000000)⟩, ⟨126, true, (134051/1000000)⟩, ⟨29, true, (61603/500000)⟩, ⟨278, true, (392629/1000000)⟩, ⟨247, true, (110683/250000)⟩, ⟨15, true, (87427/250000)⟩, ⟨38, true, (154583/500000)⟩, ⟨249, true, (361879/500000)⟩, ⟨127, true, (111393/500000)⟩, ⟨247, false, (75199/125000)⟩, ⟨17, true, (40927/250000)⟩, ⟨689, true, (245701/1000000)⟩, ⟨146, true, (162129/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨15, false, (324318865577/500000000000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 39, 42, 43, 44, 46, 47, 48, 53, 61, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [89, 6, 71], ⟨59, true, (328213/1000000)⟩⟩, ⟨.polynomial 53, [85, 84, 24], ⟨245, true, (20931/50000)⟩⟩, ⟨.polynomial 95, [86, 31, 42], ⟨124, true, (551309/1000000)⟩⟩, ⟨.polynomial 104, [13, 39, 75], ⟨125, true, (447309/1000000)⟩⟩, ⟨.polynomial 56, [14, 20, 75], ⟨259, true, (400103/1000000)⟩⟩, ⟨.polynomial 84, [34, 87, 14], ⟨128, true, (5361/12500)⟩⟩, ⟨.polynomial 57, [88, 34, 45], ⟨289, true, (1959/4000)⟩⟩, ⟨.polynomial 105, [29, 82, 79], ⟨145, true, (56381/200000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (56381/200000)⟩, ⟨289, true, (1959/4000)⟩, ⟨128, true, (5361/12500)⟩, ⟨259, true, (400103/1000000)⟩, ⟨125, true, (447309/1000000)⟩, ⟨124, true, (551309/1000000)⟩, ⟨245, true, (20931/50000)⟩, ⟨59, true, (328213/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [29, 81, 77], ⟨489, true, (414397/1000000)⟩⟩, ⟨.polynomial 59, [81, 29, 16], ⟨158, true, (225467/500000)⟩⟩, ⟨.polynomial 85, [30, 81, 79], ⟨589, true, (82241/250000)⟩⟩, ⟨.polynomial 86, [44], ⟨13, true, (87427/250000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (143619/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 97, 28, 105, 47, 98, 92], ⟨368, true, (15397/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 96, 101, 106, 38, 11, 18], ⟨146, true, (339461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 97, 102, 107, 26, 47, 36], ⟨467, true, (263799/1000000)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (263799/1000000)⟩, ⟨146, true, (339461/1000000)⟩, ⟨368, true, (15397/125000)⟩, ⟨134, false, (143619/200000)⟩, ⟨13, true, (87427/250000)⟩, ⟨589, true, (82241/250000)⟩, ⟨158, true, (225467/500000)⟩, ⟨489, true, (414397/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 98, 103, 108, 16, 51, 7], ⟨469, true, (119429/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [84, 99, 104, 109, 16, 12, 6], ⟨569, true, (170603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [82, 4, 105, 108, 51, 96, 8], ⟨156, true, (39661/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [80, 91, 57, 108, 53, 45, 46], ⟨378, true, (158007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 91, 26, 109, 112, 103, 48], ⟨267, true, (50661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [80, 35, 104, 107, 114, 9, 54], ⟨16, true, (157381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 99, 51, 108, 53, 2, 29], ⟨678, true, (199813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 100, 52, 109, 16, 42, 40], ⟨689, true, (254207/1000000)⟩⟩]
def state51 : List Endpoint := [⟨689, true, (254207/1000000)⟩, ⟨678, true, (199813/1000000)⟩, ⟨16, true, (157381/1000000)⟩, ⟨267, true, (50661/500000)⟩, ⟨378, true, (158007/1000000)⟩, ⟨156, true, (39661/100000)⟩, ⟨569, true, (170603/500000)⟩, ⟨469, true, (119429/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [81, 47, 107, 108, 54, 24, 23], ⟨69, true, (196101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [82, 48, 108, 109, 22, 21], ⟨126, true, (33649/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [83, 49, 109, 110, 61, 21], ⟨269, true, (37869/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [64, 11, 6, 111, 83, 102], ⟨146, false, (288489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [65, 12, 7, 112, 80, 19, 97], ⟨689, false, (127197/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [84, 12, 2, 113, 84], ⟨269, false, (305163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [85, 13, 3, 114, 28, 106], ⟨456, true, (47639/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 104, 47, 63, 116, 110, 50], ⟨378, true, (40213/250000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (40213/250000)⟩, ⟨456, true, (47639/200000)⟩, ⟨269, false, (305163/1000000)⟩, ⟨689, false, (127197/250000)⟩, ⟨146, false, (288489/500000)⟩, ⟨269, true, (37869/250000)⟩, ⟨126, true, (33649/250000)⟩, ⟨69, true, (196101/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨378, true, (40213/250000)⟩, ⟨456, true, (47639/200000)⟩, ⟨269, false, (305163/1000000)⟩, ⟨689, false, (127197/250000)⟩, ⟨146, false, (288489/500000)⟩, ⟨269, true, (37869/250000)⟩, ⟨126, true, (33649/250000)⟩, ⟨69, true, (196101/1000000)⟩, ⟨689, true, (254207/1000000)⟩, ⟨678, true, (199813/1000000)⟩, ⟨16, true, (157381/1000000)⟩, ⟨267, true, (50661/500000)⟩, ⟨156, true, (39661/100000)⟩, ⟨569, true, (170603/500000)⟩, ⟨469, true, (119429/250000)⟩, ⟨467, true, (263799/1000000)⟩, ⟨146, true, (339461/1000000)⟩, ⟨368, true, (15397/125000)⟩, ⟨134, false, (143619/200000)⟩, ⟨13, true, (87427/250000)⟩, ⟨489, true, (414397/1000000)⟩, ⟨145, true, (56381/200000)⟩, ⟨289, true, (1959/4000)⟩, ⟨128, true, (5361/12500)⟩, ⟨124, true, (551309/1000000)⟩, ⟨49, true, (2869/6250)⟩, ⟨34, true, (205609/500000)⟩, ⟨24, true, (541/1600)⟩, ⟨89, true, (79987/200000)⟩, ⟨379, true, (114707/1000000)⟩, ⟨234, true, (149483/1000000)⟩, ⟨168, true, (201829/1000000)⟩, ⟨257, true, (131523/1000000)⟩, ⟨346, true, (166093/1000000)⟩, ⟨369, true, (2021/15625)⟩, ⟨129, true, (121419/1000000)⟩, ⟨478, true, (228397/1000000)⟩, ⟨248, true, (150897/1000000)⟩, ⟨358, true, (112209/1000000)⟩, ⟨15, true, (87427/250000)⟩, ⟨249, true, (361879/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 32, 33, 34, 35, 37, 40, 41, 42, 44, 45, 50, 53, 57, 58, 65, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 70, 29, 43, 19, 39, 87], ⟨17, true, (32979/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [47, 69, 73, 37, 38, 56], ⟨247, false, (300273/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [48, 70, 74, 38, 26, 25, 37], ⟨127, true, (228121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 71, 75, 39, 43, 25], ⟨279, true, (87803/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 72, 76, 40, 37, 21, 38], ⟨367, true, (65789/500000)⟩⟩, ⟨.polynomial 64, [94, 91, 22], ⟨38, true, (38647/125000)⟩⟩, ⟨.polynomial 66, [94, 5, 77], ⟨15, true, (70179/200000)⟩⟩, ⟨.polynomial 106, [92, 18, 2], ⟨237, true, (3259/10000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (3259/10000)⟩, ⟨15, true, (70179/200000)⟩, ⟨38, true, (38647/125000)⟩, ⟨367, true, (65789/500000)⟩, ⟨279, true, (87803/500000)⟩, ⟨127, true, (228121/1000000)⟩, ⟨247, false, (300273/500000)⟩, ⟨17, true, (32979/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 0, [91, 90, 9], ⟨245, true, (84839/200000)⟩⟩, ⟨.polynomial 87, [92, 15, 25], ⟨124, true, (567057/1000000)⟩⟩, ⟨.polynomial 88, [93, 21, 25], ⟨247, true, (458121/1000000)⟩⟩, ⟨.polynomial 1, [0, 7, 83], ⟨249, true, (726727/1000000)⟩⟩, ⟨.polynomial 1, [67, 1, 84], ⟨279, false, (162379/500000)⟩⟩, ⟨.polynomial 96, [45, 10, 84], ⟨125, true, (113161/250000)⟩⟩, ⟨.polynomial 69, [46, 10, 84], ⟨259, true, (400129/1000000)⟩⟩, ⟨.polynomial 107, [21, 96, 46], ⟨128, true, (17177/40000)⟩⟩]
def state54 : List Endpoint := [⟨128, true, (17177/40000)⟩, ⟨259, true, (400129/1000000)⟩, ⟨125, true, (113161/250000)⟩, ⟨279, false, (162379/500000)⟩, ⟨249, true, (726727/1000000)⟩, ⟨247, true, (458121/1000000)⟩, ⟨124, true, (567057/1000000)⟩, ⟨245, true, (84839/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 70, [27, 97, 25], ⟨278, true, (78827/200000)⟩⟩, ⟨.polynomial 71, [98, 22, 25], ⟨289, true, (498683/1000000)⟩⟩, ⟨.polynomial 97, [45, 4, 110, 9, 74], ⟨25, true, (1763/8000)⟩⟩, ⟨.polynomial 5, [46, 54, 111, 7, 75], ⟨29, true, (31093/250000)⟩⟩, ⟨.polynomial 100, [10, 102, 103, 6, 77], ⟨126, true, (137437/1000000)⟩⟩, ⟨.polynomial 8, [104, 6, 9, 103, 78], ⟨269, true, (3797/25000)⟩⟩, ⟨.polynomial 13, [41, 60, 16, 99, 86], ⟨138, true, (117507/500000)⟩⟩, ⟨.polynomial 89, [103, 0, 101, 100, 41], ⟨358, true, (56363/500000)⟩⟩]
def state55 : List Endpoint := [⟨358, true, (56363/500000)⟩, ⟨138, true, (117507/500000)⟩, ⟨269, true, (3797/25000)⟩, ⟨126, true, (137437/1000000)⟩, ⟨29, true, (31093/250000)⟩, ⟨25, true, (1763/8000)⟩, ⟨289, true, (498683/1000000)⟩, ⟨278, true, (78827/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [54, 44, 12, 102, 75], ⟨248, true, (157727/1000000)⟩⟩, ⟨.polynomial 74, [15, 45, 0, 98, 80], ⟨148, true, (4977/15625)⟩⟩, ⟨.polynomial 75, [45, 47, 19, 105, 76], ⟨14, true, (4564/15625)⟩⟩, ⟨.polynomial 90, [110, 40, 109, 41, 29], ⟨456, true, (24957/100000)⟩⟩, ⟨.polynomial 108, [20, 100, 17, 57, 15], ⟨347, true, (127569/500000)⟩⟩, ⟨.polynomial 101, [18, 100, 61, 103, 82], ⟨457, true, (98691/1000000)⟩⟩, ⟨.polynomial 17, [19, 98, 13, 102, 17], ⟨478, true, (122029/500000)⟩⟩, ⟨.polynomial 102, [63, 99, 14, 101, 18], ⟨578, true, (150531/1000000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (150531/1000000)⟩, ⟨478, true, (122029/500000)⟩, ⟨457, true, (98691/1000000)⟩, ⟨347, true, (127569/500000)⟩, ⟨456, true, (24957/100000)⟩, ⟨14, true, (4564/15625)⟩, ⟨148, true, (4977/15625)⟩, ⟨248, true, (157727/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 18, [26, 52, 60, 110, 94], ⟨389, true, (59663/250000)⟩⟩, ⟨.polynomial 19, [13, 106, 120, 21, 94], ⟨129, true, (61069/500000)⟩⟩, ⟨.polynomial 20, [0, 54, 16, 107, 89], ⟨189, true, (43327/200000)⟩⟩, ⟨.polynomial 21, [23, 103, 17, 107, 81], ⟨279, true, (177329/1000000)⟩⟩, ⟨.polynomial 26, [11, 43, 56, 127, 24, 122, 88], ⟨46, true, (156477/1000000)⟩⟩, ⟨.polynomial 92, [114, 120, 49, 67, 113, 28, 93], ⟨356, true, (84793/500000)⟩⟩, ⟨.polynomial 33, [111, 123, 4, 71, 26, 114, 94], ⟨369, true, (1303/10000)⟩⟩, ⟨.polynomial 34, [14, 0, 59, 124, 27, 56, 91], ⟨346, true, (33933/200000)⟩⟩]
def state57 : List Endpoint := [⟨346, true, (33933/200000)⟩, ⟨369, true, (1303/10000)⟩, ⟨356, true, (84793/500000)⟩, ⟨46, true, (156477/1000000)⟩, ⟨279, true, (177329/1000000)⟩, ⟨189, true, (43327/200000)⟩, ⟨129, true, (61069/500000)⟩, ⟨389, true, (59663/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨346, true, (33933/200000)⟩, ⟨369, true, (1303/10000)⟩, ⟨356, true, (84793/500000)⟩, ⟨46, true, (156477/1000000)⟩, ⟨279, true, (177329/1000000)⟩, ⟨189, true, (43327/200000)⟩, ⟨129, true, (61069/500000)⟩, ⟨389, true, (59663/250000)⟩, ⟨578, true, (150531/1000000)⟩, ⟨478, true, (122029/500000)⟩, ⟨457, true, (98691/1000000)⟩, ⟨347, true, (127569/500000)⟩, ⟨456, true, (24957/100000)⟩, ⟨14, true, (4564/15625)⟩, ⟨148, true, (4977/15625)⟩, ⟨248, true, (157727/1000000)⟩, ⟨358, true, (56363/500000)⟩, ⟨269, true, (3797/25000)⟩, ⟨126, true, (137437/1000000)⟩, ⟨25, true, (1763/8000)⟩, ⟨278, true, (78827/200000)⟩, ⟨128, true, (17177/40000)⟩, ⟨279, false, (162379/500000)⟩, ⟨249, true, (726727/1000000)⟩, ⟨247, true, (458121/1000000)⟩, ⟨124, true, (567057/1000000)⟩, ⟨15, true, (70179/200000)⟩, ⟨38, true, (38647/125000)⟩, ⟨127, true, (228121/1000000)⟩, ⟨247, false, (300273/500000)⟩, ⟨378, true, (40213/250000)⟩, ⟨689, false, (127197/250000)⟩, ⟨146, false, (288489/500000)⟩, ⟨689, true, (254207/1000000)⟩, ⟨16, true, (157381/1000000)⟩, ⟨156, true, (39661/100000)⟩, ⟨569, true, (170603/500000)⟩, ⟨469, true, (119429/250000)⟩, ⟨146, true, (339461/1000000)⟩, ⟨134, false, (143619/200000)⟩, ⟨13, true, (87427/250000)⟩, ⟨489, true, (414397/1000000)⟩, ⟨145, true, (56381/200000)⟩, ⟨49, true, (2869/6250)⟩, ⟨34, true, (205609/500000)⟩, ⟨24, true, (541/1600)⟩, ⟨379, true, (114707/1000000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨24, false, (26647838833/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 27, 28, 29, 30, 33, 34, 37, 38, 40, 43, 44, 48, 50, 52, 53, 54, 56, 58, 59, 60, 61, 65, 66, 67, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [96, 14, 16, 13, 27, 42, 39], ⟨58, true, (201419/500000)⟩⟩, ⟨.polynomial 109, [99, 38, 7, 4, 94, 90, 33], ⟨29, true, (62557/500000)⟩⟩, ⟨.polynomial 80, [21, 82, 28, 26, 100, 12, 62], ⟨47, true, (116057/500000)⟩⟩, ⟨.polynomial 110, [48, 39, 46, 91, 1, 15, 64], ⟨56, true, (216109/1000000)⟩⟩, ⟨.polynomial 39, [49, 80, 27, 98, 2, 14, 71], ⟨257, true, (33249/250000)⟩⟩, ⟨.polynomial 81, [21, 39, 4, 87, 32, 40, 75], ⟨168, true, (205401/1000000)⟩⟩, ⟨.polynomial 93, [90, 23, 21, 7, 96, 43, 37], ⟨234, true, (6219/40000)⟩⟩, ⟨.polynomial 42, [32, 81, 86, 27, 13, 16, 68], ⟨178, true, (219789/1000000)⟩⟩]
def state58 : List Endpoint := [⟨178, true, (219789/1000000)⟩, ⟨234, true, (6219/40000)⟩, ⟨168, true, (205401/1000000)⟩, ⟨257, true, (33249/250000)⟩, ⟨56, true, (216109/1000000)⟩, ⟨47, true, (116057/500000)⟩, ⟨29, true, (62557/500000)⟩, ⟨58, true, (201419/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 82, [52, 83, 21, 54, 48, 86, 47], ⟨79, true, (29041/200000)⟩⟩, ⟨.polynomial 83, [53, 83, 93, 0, 36, 87, 77], ⟨379, true, (29053/250000)⟩⟩, ⟨.polynomial 94, [35, 84, 31, 88, 25, 85, 32], ⟨148, true, (330527/1000000)⟩⟩, ⟨.polynomial 103, [55, 16, 24, 18, 51, 52, 50], ⟨89, true, (21147/50000)⟩⟩, ⟨.polynomial 46, [109, 15, 101], ⟨24, true, (342477/1000000)⟩⟩, ⟨.polynomial 47, [108, 16, 13], ⟨34, true, (209571/500000)⟩⟩, ⟨.polynomial 49, [11, 5, 92], ⟨49, true, (470319/1000000)⟩⟩, ⟨.polynomial 51, [109, 6, 91], ⟨59, true, (66241/200000)⟩⟩]
def state59 : List Endpoint := [⟨59, true, (66241/200000)⟩, ⟨49, true, (470319/1000000)⟩, ⟨34, true, (209571/500000)⟩, ⟨24, true, (342477/1000000)⟩, ⟨89, true, (21147/50000)⟩, ⟨148, true, (330527/1000000)⟩, ⟨379, true, (29053/250000)⟩, ⟨79, true, (29041/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 52, [107, 33, 17], ⟨239, true, (18759/50000)⟩⟩, ⟨.polynomial 53, [106, 105, 29], ⟨245, true, (43557/100000)⟩⟩, ⟨.polynomial 95, [107, 36, 56], ⟨124, true, (284949/500000)⟩⟩, ⟨.polynomial 54, [43, 23, 97], ⟨249, true, (14569/20000)⟩⟩, ⟨.polynomial 104, [15, 48, 97], ⟨125, true, (454117/1000000)⟩⟩, ⟨.polynomial 56, [16, 25, 97], ⟨259, true, (16133/40000)⟩⟩, ⟨.polynomial 84, [40, 109, 16], ⟨128, true, (217919/500000)⟩⟩, ⟨.polynomial 57, [110, 40, 56], ⟨289, true, (499087/1000000)⟩⟩]
def state60 : List Endpoint := [⟨289, true, (499087/1000000)⟩, ⟨128, true, (217919/500000)⟩, ⟨259, true, (16133/40000)⟩, ⟨125, true, (454117/1000000)⟩, ⟨249, true, (14569/20000)⟩, ⟨124, true, (284949/500000)⟩, ⟨245, true, (43557/100000)⟩, ⟨239, true, (18759/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 111, [35, 14, 102], ⟨349, true, (9287/20000)⟩⟩, ⟨.polynomial 105, [35, 105, 102], ⟨145, true, (284691/1000000)⟩⟩, ⟨.polynomial 58, [35, 104, 100], ⟨489, true, (215029/500000)⟩⟩, ⟨.polynomial 59, [104, 35, 19], ⟨158, true, (11583/25000)⟩⟩, ⟨.polynomial 85, [36, 104, 102], ⟨589, true, (336531/1000000)⟩⟩, ⟨.polynomial 112, [2, 76], ⟨468, true, (83187/500000)⟩⟩, ⟨.polynomial 86, [56], ⟨13, true, (70179/200000)⟩⟩, ⟨.polynomial 60, [5], ⟨134, false, (715309/1000000)⟩⟩]
def state61 : List Endpoint := [⟨134, false, (715309/1000000)⟩, ⟨13, true, (70179/200000)⟩, ⟨468, true, (83187/500000)⟩, ⟨589, true, (336531/1000000)⟩, ⟨158, true, (11583/25000)⟩, ⟨489, true, (215029/500000)⟩, ⟨145, true, (284691/1000000)⟩, ⟨349, true, (9287/20000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [105, 121, 35, 129, 59, 122, 116], ⟨368, true, (123177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [105, 120, 125, 130, 46, 14, 22], ⟨146, true, (348659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [106, 121, 126, 131, 31, 58, 43], ⟨467, true, (10987/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [107, 122, 127, 132, 20, 15, 8], ⟨469, true, (490631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [108, 123, 128, 133, 20, 14, 7], ⟨569, true, (345057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [106, 4, 129, 132, 63, 120, 9], ⟨156, true, (199729/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [104, 114, 29, 132, 135, 126, 55], ⟨267, true, (50721/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [104, 41, 127, 130, 137, 8, 65], ⟨16, true, (157679/1000000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (157679/1000000)⟩, ⟨267, true, (50721/500000)⟩, ⟨156, true, (199729/500000)⟩, ⟨569, true, (345057/1000000)⟩, ⟨469, true, (490631/1000000)⟩, ⟨467, true, (10987/40000)⟩, ⟨146, true, (348659/1000000)⟩, ⟨368, true, (123177/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨16, true, (157679/1000000)⟩, ⟨267, true, (50721/500000)⟩, ⟨156, true, (199729/500000)⟩, ⟨569, true, (345057/1000000)⟩, ⟨469, true, (490631/1000000)⟩, ⟨467, true, (10987/40000)⟩, ⟨146, true, (348659/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨134, false, (715309/1000000)⟩, ⟨13, true, (70179/200000)⟩, ⟨468, true, (83187/500000)⟩, ⟨489, true, (215029/500000)⟩, ⟨145, true, (284691/1000000)⟩, ⟨349, true, (9287/20000)⟩, ⟨289, true, (499087/1000000)⟩, ⟨128, true, (217919/500000)⟩, ⟨259, true, (16133/40000)⟩, ⟨125, true, (454117/1000000)⟩, ⟨249, true, (14569/20000)⟩, ⟨124, true, (284949/500000)⟩, ⟨245, true, (43557/100000)⟩, ⟨239, true, (18759/50000)⟩, ⟨59, true, (66241/200000)⟩, ⟨49, true, (470319/1000000)⟩, ⟨34, true, (209571/500000)⟩, ⟨24, true, (342477/1000000)⟩, ⟨89, true, (21147/50000)⟩, ⟨379, true, (29053/250000)⟩, ⟨178, true, (219789/1000000)⟩, ⟨234, true, (6219/40000)⟩, ⟨168, true, (205401/1000000)⟩, ⟨257, true, (33249/250000)⟩, ⟨56, true, (216109/1000000)⟩, ⟨29, true, (62557/500000)⟩, ⟨346, true, (33933/200000)⟩, ⟨369, true, (1303/10000)⟩, ⟨46, true, (156477/1000000)⟩, ⟨279, true, (177329/1000000)⟩, ⟨189, true, (43327/200000)⟩, ⟨129, true, (61069/500000)⟩, ⟨389, true, (59663/250000)⟩, ⟨478, true, (122029/500000)⟩, ⟨457, true, (98691/1000000)⟩, ⟨456, true, (24957/100000)⟩, ⟨248, true, (157727/1000000)⟩, ⟨358, true, (56363/500000)⟩, ⟨126, true, (137437/1000000)⟩, ⟨278, true, (78827/200000)⟩, ⟨247, true, (458121/1000000)⟩, ⟨15, true, (70179/200000)⟩, ⟨247, false, (300273/500000)⟩, ⟨378, true, (40213/250000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨357, true, (76157/500000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 40, 41, 43, 44, 45, 46, 47, 49, 50, 52, 55, 56, 58, 60, 64, 66, 69, 70, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 86, 46, 95, 47, 51, 28], ⟨678, true, (202749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 87, 47, 96, 15, 41, 39], ⟨689, true, (261797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 45, 94, 95, 35, 25, 24], ⟨69, true, (199419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 46, 95, 96, 22, 20], ⟨126, true, (138019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 47, 96, 97, 22, 20], ⟨269, true, (152543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [55, 10, 6, 98, 72, 89], ⟨146, false, (576287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [56, 11, 7, 99, 69, 17, 84], ⟨689, false, (252623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [73, 11, 2, 100, 73], ⟨269, false, (36531/125000)⟩⟩]
def state63 : List Endpoint := [⟨269, false, (36531/125000)⟩, ⟨689, false, (252623/500000)⟩, ⟨146, false, (576287/1000000)⟩, ⟨269, true, (152543/1000000)⟩, ⟨126, true, (138019/1000000)⟩, ⟨69, true, (199419/1000000)⟩, ⟨689, true, (261797/1000000)⟩, ⟨678, true, (202749/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [74, 12, 3, 101, 28, 93], ⟨456, true, (126931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [75, 91, 46, 57, 38, 22], ⟨347, true, (129691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 92, 47, 58, 104, 98, 50], ⟨378, true, (84591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [77, 93, 48, 59, 32, 73], ⟨379, false, (264661/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 92, 39, 66, 21, 61, 109], ⟨17, true, (165751/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 94, 97, 55, 49, 45, 13], ⟨67, true, (166587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [71, 92, 96, 55, 58, 80], ⟨247, false, (299779/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 93, 97, 56, 34, 30, 54], ⟨127, true, (29041/125000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (29041/125000)⟩, ⟨247, false, (299779/500000)⟩, ⟨67, true, (166587/1000000)⟩, ⟨17, true, (165751/1000000)⟩, ⟨379, false, (264661/1000000)⟩, ⟨378, true, (84591/500000)⟩, ⟨347, true, (129691/500000)⟩, ⟨456, true, (126931/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [73, 94, 98, 57, 34, 30], ⟨279, true, (177637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [74, 95, 99, 58, 51, 24, 52], ⟨367, true, (132609/1000000)⟩⟩, ⟨.polynomial 113, [117, 4, 0], ⟨37, true, (98049/250000)⟩⟩, ⟨.polynomial 64, [118, 115, 26], ⟨38, true, (309177/1000000)⟩⟩, ⟨.polynomial 65, [119, 17, 55], ⟨39, true, (422719/1000000)⟩⟩, ⟨.polynomial 66, [119, 8, 102], ⟨15, true, (351751/1000000)⟩⟩, ⟨.polynomial 106, [117, 23, 4], ⟨237, true, (327051/1000000)⟩⟩, ⟨.polynomial 0, [116, 115, 14], ⟨245, true, (219931/500000)⟩⟩]
def state65 : List Endpoint := [⟨245, true, (219931/500000)⟩, ⟨237, true, (327051/1000000)⟩, ⟨15, true, (351751/1000000)⟩, ⟨39, true, (422719/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨37, true, (98049/250000)⟩, ⟨367, true, (132609/1000000)⟩, ⟨279, true, (177637/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨245, true, (219931/500000)⟩, ⟨237, true, (327051/1000000)⟩, ⟨15, true, (351751/1000000)⟩, ⟨39, true, (422719/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨37, true, (98049/250000)⟩, ⟨279, true, (177637/1000000)⟩, ⟨127, true, (29041/125000)⟩, ⟨247, false, (299779/500000)⟩, ⟨379, false, (264661/1000000)⟩, ⟨378, true, (84591/500000)⟩, ⟨347, true, (129691/500000)⟩, ⟨269, false, (36531/125000)⟩, ⟨689, false, (252623/500000)⟩, ⟨146, false, (576287/1000000)⟩, ⟨269, true, (152543/1000000)⟩, ⟨126, true, (138019/1000000)⟩, ⟨69, true, (199419/1000000)⟩, ⟨689, true, (261797/1000000)⟩, ⟨678, true, (202749/1000000)⟩, ⟨16, true, (157679/1000000)⟩, ⟨267, true, (50721/500000)⟩, ⟨156, true, (199729/500000)⟩, ⟨569, true, (345057/1000000)⟩, ⟨469, true, (490631/1000000)⟩, ⟨467, true, (10987/40000)⟩, ⟨146, true, (348659/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨134, false, (715309/1000000)⟩, ⟨13, true, (70179/200000)⟩, ⟨468, true, (83187/500000)⟩, ⟨489, true, (215029/500000)⟩, ⟨145, true, (284691/1000000)⟩, ⟨49, true, (470319/1000000)⟩, ⟨34, true, (209571/500000)⟩, ⟨24, true, (342477/1000000)⟩, ⟨89, true, (21147/50000)⟩, ⟨379, true, (29053/250000)⟩, ⟨234, true, (6219/40000)⟩, ⟨168, true, (205401/1000000)⟩, ⟨257, true, (33249/250000)⟩, ⟨346, true, (33933/200000)⟩, ⟨129, true, (61069/500000)⟩, ⟨358, true, (56363/500000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 47, 48, 49, 50, 51, 53, 54, 55, 58, 63, 69, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 87, [84, 16, 26], ⟨124, true, (289839/500000)⟩⟩, ⟨.polynomial 88, [85, 22, 26], ⟨247, true, (469117/1000000)⟩⟩, ⟨.polynomial 1, [0, 8, 75], ⟨249, true, (369877/500000)⟩⟩, ⟨.polynomial 1, [60, 1, 76], ⟨279, false, (156881/500000)⟩⟩, ⟨.polynomial 96, [44, 11, 76], ⟨125, true, (114581/250000)⟩⟩, ⟨.polynomial 107, [21, 87, 44], ⟨128, true, (21821/50000)⟩⟩, ⟨.polynomial 70, [27, 88, 25], ⟨278, true, (397191/1000000)⟩⟩, ⟨.polynomial 71, [89, 22, 25], ⟨289, true, (25367/50000)⟩⟩]
def state66 : List Endpoint := [⟨289, true, (25367/50000)⟩, ⟨278, true, (397191/1000000)⟩, ⟨128, true, (21821/50000)⟩, ⟨125, true, (114581/250000)⟩, ⟨279, false, (156881/500000)⟩, ⟨249, true, (369877/500000)⟩, ⟨247, true, (469117/1000000)⟩, ⟨124, true, (289839/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 2, [19, 45, 81], ⟨349, true, (234297/500000)⟩⟩, ⟨.polynomial 5, [44, 51, 102, 6, 67], ⟨29, true, (63323/500000)⟩⟩, ⟨.polynomial 100, [9, 93, 94, 5, 69], ⟨126, true, (2186/15625)⟩⟩, ⟨.polynomial 13, [40, 54, 15, 89, 77], ⟨138, true, (117689/500000)⟩⟩, ⟨.polynomial 89, [93, 0, 91, 90, 40], ⟨358, true, (56617/500000)⟩⟩, ⟨.polynomial 14, [51, 44, 10, 92, 66], ⟨248, true, (16519/100000)⟩⟩, ⟨.polynomial 74, [13, 45, 0, 88, 71], ⟨148, true, (337241/1000000)⟩⟩, ⟨.polynomial 75, [44, 47, 17, 95, 67], ⟨14, true, (294047/1000000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (294047/1000000)⟩, ⟨148, true, (337241/1000000)⟩, ⟨248, true, (16519/100000)⟩, ⟨358, true, (56617/500000)⟩, ⟨138, true, (117689/500000)⟩, ⟨126, true, (2186/15625)⟩, ⟨29, true, (63323/500000)⟩, ⟨349, true, (234297/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 90, [100, 39, 99, 40, 62], ⟨269, true, (38551/250000)⟩⟩, ⟨.polynomial 90, [101, 40, 100, 41, 29], ⟨456, true, (53187/200000)⟩⟩, ⟨.polynomial 108, [19, 91, 16, 55, 14], ⟨347, true, (270691/1000000)⟩⟩, ⟨.polynomial 101, [17, 91, 59, 94, 74], ⟨457, true, (50389/500000)⟩⟩, ⟨.polynomial 17, [18, 89, 13, 93, 16], ⟨478, true, (32097/125000)⟩⟩, ⟨.polynomial 102, [61, 90, 14, 92, 17], ⟨578, true, (157149/1000000)⟩⟩, ⟨.polynomial 18, [26, 53, 58, 101, 86], ⟨389, true, (248731/1000000)⟩⟩, ⟨.polynomial 19, [13, 97, 111, 20, 86], ⟨129, true, (62171/500000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (62171/500000)⟩, ⟨389, true, (248731/1000000)⟩, ⟨578, true, (157149/1000000)⟩, ⟨478, true, (32097/125000)⟩, ⟨457, true, (50389/500000)⟩, ⟨347, true, (270691/1000000)⟩, ⟨456, true, (53187/200000)⟩, ⟨269, true, (38551/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 98, [27, 98, 112, 15, 87], ⟨139, true, (96433/500000)⟩⟩, ⟨.polynomial 20, [1, 56, 17, 99, 82], ⟨189, true, (111329/500000)⟩⟩, ⟨.polynomial 21, [23, 95, 18, 99, 74], ⟨279, true, (180467/1000000)⟩⟩, ⟨.polynomial 26, [13, 44, 58, 119, 24, 114, 81], ⟨46, true, (161819/1000000)⟩⟩, ⟨.polynomial 92, [106, 112, 50, 66, 105, 28, 86], ⟨356, true, (174481/1000000)⟩⟩, ⟨.polynomial 114, [108, 12, 60, 115, 6, 113, 82], ⟨268, true, (94331/1000000)⟩⟩, ⟨.polynomial 78, [60, 5, 61, 107, 54, 18, 58], ⟨689, true, (131109/500000)⟩⟩, ⟨.polynomial 33, [105, 117, 7, 72, 28, 108, 89], ⟨369, true, (26523/200000)⟩⟩]
def state69 : List Endpoint := [⟨369, true, (26523/200000)⟩, ⟨689, true, (131109/500000)⟩, ⟨268, true, (94331/1000000)⟩, ⟨356, true, (174481/1000000)⟩, ⟨46, true, (161819/1000000)⟩, ⟨279, true, (180467/1000000)⟩, ⟨189, true, (111329/500000)⟩, ⟨139, true, (96433/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 34, [18, 0, 63, 118, 29, 59, 86], ⟨346, true, (174707/1000000)⟩⟩, ⟨.polynomial 79, [124, 18, 20, 17, 37, 65, 61], ⟨58, true, (52503/125000)⟩⟩, ⟨.polynomial 115, [29, 6, 36, 118, 127, 16, 48], ⟨25, true, (28547/125000)⟩⟩, ⟨.polynomial 109, [128, 59, 11, 7, 123, 119, 49], ⟨29, true, (129099/1000000)⟩⟩, ⟨.polynomial 80, [1, 111, 38, 34, 129, 16, 92], ⟨47, true, (4769/20000)⟩⟩, ⟨.polynomial 116, [128, 110, 126, 28, 42, 113, 100], ⟨357, true, (154577/1000000)⟩⟩, ⟨.polynomial 110, [73, 61, 71, 121, 2, 20, 95], ⟨56, true, (44811/200000)⟩⟩, ⟨.polynomial 39, [74, 110, 36, 128, 3, 19, 102], ⟨257, true, (135717/1000000)⟩⟩]
def state70 : List Endpoint := [⟨257, true, (135717/1000000)⟩, ⟨56, true, (44811/200000)⟩, ⟨357, true, (154577/1000000)⟩, ⟨47, true, (4769/20000)⟩, ⟨29, true, (129099/1000000)⟩, ⟨25, true, (28547/125000)⟩, ⟨58, true, (52503/125000)⟩, ⟨346, true, (174707/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨257, true, (135717/1000000)⟩, ⟨56, true, (44811/200000)⟩, ⟨357, true, (154577/1000000)⟩, ⟨47, true, (4769/20000)⟩, ⟨29, true, (129099/1000000)⟩, ⟨58, true, (52503/125000)⟩, ⟨346, true, (174707/1000000)⟩, ⟨369, true, (26523/200000)⟩, ⟨689, true, (131109/500000)⟩, ⟨268, true, (94331/1000000)⟩, ⟨356, true, (174481/1000000)⟩, ⟨46, true, (161819/1000000)⟩, ⟨279, true, (180467/1000000)⟩, ⟨189, true, (111329/500000)⟩, ⟨129, true, (62171/500000)⟩, ⟨389, true, (248731/1000000)⟩, ⟨578, true, (157149/1000000)⟩, ⟨478, true, (32097/125000)⟩, ⟨457, true, (50389/500000)⟩, ⟨347, true, (270691/1000000)⟩, ⟨456, true, (53187/200000)⟩, ⟨269, true, (38551/250000)⟩, ⟨14, true, (294047/1000000)⟩, ⟨248, true, (16519/100000)⟩, ⟨358, true, (56617/500000)⟩, ⟨126, true, (2186/15625)⟩, ⟨278, true, (397191/1000000)⟩, ⟨128, true, (21821/50000)⟩, ⟨279, false, (156881/500000)⟩, ⟨247, true, (469117/1000000)⟩, ⟨124, true, (289839/500000)⟩, ⟨15, true, (351751/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨127, true, (29041/125000)⟩, ⟨247, false, (299779/500000)⟩, ⟨379, false, (264661/1000000)⟩, ⟨378, true, (84591/500000)⟩, ⟨689, false, (252623/500000)⟩, ⟨678, true, (202749/1000000)⟩, ⟨16, true, (157679/1000000)⟩, ⟨267, true, (50721/500000)⟩, ⟨156, true, (199729/500000)⟩, ⟨469, true, (490631/1000000)⟩, ⟨146, true, (348659/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨134, false, (715309/1000000)⟩, ⟨13, true, (70179/200000)⟩, ⟨489, true, (215029/500000)⟩, ⟨34, true, (209571/500000)⟩, ⟨379, true, (29053/250000)⟩, ⟨469, false, (313619/500000)⟩, ⟨356, false, (26181/50000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 33, 34, 36, 38, 39, 42, 44, 47, 48, 49, 50, 53, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 74, 77, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 81, [24, 39, 5, 83, 32, 41, 72], ⟨168, true, (52099/250000)⟩⟩, ⟨.polynomial 93, [86, 22, 24, 8, 91, 43, 38], ⟨234, true, (40513/250000)⟩⟩, ⟨.polynomial 42, [32, 77, 82, 28, 16, 19, 65], ⟨178, true, (112261/500000)⟩⟩, ⟨.polynomial 82, [51, 79, 25, 52, 49, 82, 48], ⟨79, true, (147887/1000000)⟩⟩, ⟨.polynomial 83, [52, 79, 89, 0, 36, 83, 39], ⟨48, true, (76973/250000)⟩⟩, ⟨.polynomial 83, [53, 80, 90, 1, 37, 84, 75], ⟨379, true, (29409/250000)⟩⟩, ⟨.polynomial 94, [36, 81, 33, 85, 29, 82, 34], ⟨148, true, (350137/1000000)⟩⟩, ⟨.polynomial 103, [55, 20, 29, 22, 53, 54, 52], ⟨89, true, (443681/1000000)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (443681/1000000)⟩, ⟨148, true, (350137/1000000)⟩, ⟨379, true, (29409/250000)⟩, ⟨48, true, (76973/250000)⟩, ⟨79, true, (147887/1000000)⟩, ⟨178, true, (112261/500000)⟩, ⟨234, true, (40513/250000)⟩, ⟨168, true, (52099/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 46, [105, 19, 97], ⟨24, true, (347819/1000000)⟩⟩, ⟨.polynomial 49, [12, 5, 88], ⟨49, true, (479337/1000000)⟩⟩, ⟨.polynomial 51, [104, 6, 87], ⟨59, true, (333887/1000000)⟩⟩, ⟨.polynomial 52, [102, 32, 18], ⟨239, true, (379819/1000000)⟩⟩, ⟨.polynomial 53, [101, 100, 32], ⟨245, true, (90387/200000)⟩⟩, ⟨.polynomial 95, [102, 38, 56], ⟨124, true, (581563/1000000)⟩⟩, ⟨.polynomial 54, [43, 26, 93], ⟨249, true, (92823/125000)⟩⟩, ⟨.polynomial 104, [15, 48, 93], ⟨125, true, (92209/200000)⟩⟩]
def state72 : List Endpoint := [⟨125, true, (92209/200000)⟩, ⟨249, true, (92823/125000)⟩, ⟨124, true, (581563/1000000)⟩, ⟨245, true, (90387/200000)⟩, ⟨239, true, (379819/1000000)⟩, ⟨59, true, (333887/1000000)⟩, ⟨49, true, (479337/1000000)⟩, ⟨24, true, (347819/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 56, [16, 28, 93], ⟨259, true, (12787/31250)⟩⟩, ⟨.polynomial 84, [42, 26, 16], ⟨128, true, (442631/1000000)⟩⟩, ⟨.polynomial 117, [58, 27, 56], ⟨278, true, (199261/500000)⟩⟩, ⟨.polynomial 57, [28, 40, 27], ⟨289, true, (510753/1000000)⟩⟩, ⟨.polynomial 111, [39, 14, 99], ⟨349, true, (481327/1000000)⟩⟩, ⟨.polynomial 105, [39, 102, 99], ⟨145, true, (143389/500000)⟩⟩, ⟨.polynomial 58, [39, 101, 97], ⟨489, true, (55347/125000)⟩⟩, ⟨.polynomial 59, [101, 39, 20], ⟨158, true, (474671/1000000)⟩⟩]
def state73 : List Endpoint := [⟨158, true, (474671/1000000)⟩, ⟨489, true, (55347/125000)⟩, ⟨145, true, (143389/500000)⟩, ⟨349, true, (481327/1000000)⟩, ⟨289, true, (510753/1000000)⟩, ⟨278, true, (199261/500000)⟩, ⟨128, true, (442631/1000000)⟩, ⟨259, true, (12787/31250)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 85, [40, 101, 99], ⟨589, true, (343149/1000000)⟩⟩, ⟨.polynomial 112, [2, 75], ⟨468, true, (85647/500000)⟩⟩, ⟨.polynomial 86, [57], ⟨13, true, (351751/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨134, false, (356611/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [102, 37, 120, 125, 50, 14, 21], ⟨146, true, (177753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [103, 38, 121, 126, 32, 58, 46], ⟨467, true, (141493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [104, 39, 122, 127, 20, 15, 7], ⟨469, true, (251517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [105, 40, 123, 128, 20, 14, 6], ⟨569, true, (349011/1000000)⟩⟩]
def state74 : List Endpoint := [⟨569, true, (349011/1000000)⟩, ⟨469, true, (251517/500000)⟩, ⟨467, true, (141493/500000)⟩, ⟨146, true, (177753/500000)⟩, ⟨134, false, (356611/500000)⟩, ⟨13, true, (351751/1000000)⟩, ⟨468, true, (85647/500000)⟩, ⟨589, true, (343149/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [103, 76, 124, 127, 63, 116, 8], ⟨156, true, (401913/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [101, 110, 29, 127, 130, 121, 54], ⟨267, true, (4071/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [101, 44, 122, 125, 132, 7, 65], ⟨16, true, (78947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [101, 118, 60, 126, 16, 71, 32], ⟨678, true, (104999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [102, 119, 61, 127, 16, 51, 49], ⟨689, true, (269587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [102, 57, 125, 126, 41, 27, 26], ⟨69, true, (101953/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [103, 58, 126, 127, 24, 22], ⟨126, true, (5621/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [104, 59, 127, 128, 24, 22], ⟨269, true, (77619/500000)⟩⟩]
def state75 : List Endpoint := [⟨269, true, (77619/500000)⟩, ⟨126, true, (5621/40000)⟩, ⟨69, true, (101953/500000)⟩, ⟨689, true, (269587/1000000)⟩, ⟨678, true, (104999/500000)⟩, ⟨16, true, (78947/500000)⟩, ⟨267, true, (4071/40000)⟩, ⟨156, true, (401913/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨269, true, (77619/500000)⟩, ⟨126, true, (5621/40000)⟩, ⟨69, true, (101953/500000)⟩, ⟨689, true, (269587/1000000)⟩, ⟨678, true, (104999/500000)⟩, ⟨16, true, (78947/500000)⟩, ⟨267, true, (4071/40000)⟩, ⟨156, true, (401913/1000000)⟩, ⟨569, true, (349011/1000000)⟩, ⟨469, true, (251517/500000)⟩, ⟨467, true, (141493/500000)⟩, ⟨146, true, (177753/500000)⟩, ⟨134, false, (356611/500000)⟩, ⟨13, true, (351751/1000000)⟩, ⟨468, true, (85647/500000)⟩, ⟨489, true, (55347/125000)⟩, ⟨145, true, (143389/500000)⟩, ⟨349, true, (481327/1000000)⟩, ⟨289, true, (510753/1000000)⟩, ⟨128, true, (442631/1000000)⟩, ⟨249, true, (92823/125000)⟩, ⟨124, true, (581563/1000000)⟩, ⟨245, true, (90387/200000)⟩, ⟨239, true, (379819/1000000)⟩, ⟨59, true, (333887/1000000)⟩, ⟨49, true, (479337/1000000)⟩, ⟨24, true, (347819/1000000)⟩, ⟨89, true, (443681/1000000)⟩, ⟨379, true, (29409/250000)⟩, ⟨48, true, (76973/250000)⟩, ⟨234, true, (40513/250000)⟩, ⟨168, true, (52099/250000)⟩, ⟨257, true, (135717/1000000)⟩, ⟨56, true, (44811/200000)⟩, ⟨357, true, (154577/1000000)⟩, ⟨346, true, (174707/1000000)⟩, ⟨369, true, (26523/200000)⟩, ⟨268, true, (94331/1000000)⟩, ⟨46, true, (161819/1000000)⟩, ⟨279, true, (180467/1000000)⟩, ⟨129, true, (62171/500000)⟩, ⟨389, true, (248731/1000000)⟩, ⟨478, true, (32097/125000)⟩, ⟨457, true, (50389/500000)⟩, ⟨248, true, (16519/100000)⟩, ⟨358, true, (56617/500000)⟩, ⟨247, true, (469117/1000000)⟩, ⟨15, true, (351751/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨247, false, (299779/500000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨356, false, (26181/50000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨145, false, (56026910317/100000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨345, true, (134247/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 40, 41, 42, 46, 47, 49, 51, 52, 54, 55, 57, 58, 63, 64, 69, 71, 72, 74, 84, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [49, 10, 6, 89, 64, 81], ⟨146, false, (35957/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [50, 11, 7, 90, 61, 16, 76], ⟨689, false, (501751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [65, 11, 2, 91, 65], ⟨269, false, (55969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [66, 12, 3, 92, 25, 85], ⟨456, true, (269429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [67, 83, 43, 50, 34, 21], ⟨347, true, (275003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 84, 44, 51, 95, 90, 46], ⟨378, true, (22051/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [69, 85, 45, 52, 29, 65], ⟨379, false, (253859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 84, 35, 41, 20, 54, 100], ⟨17, true, (166489/1000000)⟩⟩]
def state76 : List Endpoint := [⟨17, true, (166489/1000000)⟩, ⟨379, false, (253859/1000000)⟩, ⟨378, true, (22051/125000)⟩, ⟨347, true, (275003/1000000)⟩, ⟨456, true, (269429/1000000)⟩, ⟨269, false, (55969/200000)⟩, ⟨689, false, (501751/1000000)⟩, ⟨146, false, (35957/62500)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 86, 89, 51, 46, 41, 13], ⟨67, true, (169527/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [63, 84, 88, 51, 53, 72], ⟨247, false, (299239/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [64, 85, 89, 52, 31, 29, 50], ⟨127, true, (118283/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [65, 86, 90, 53, 31, 29], ⟨279, true, (18137/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [66, 87, 91, 54, 47, 62, 48], ⟨367, true, (33601/250000)⟩⟩, ⟨.polynomial 113, [108, 4, 0], ⟨37, true, (396931/1000000)⟩⟩, ⟨.polynomial 65, [109, 16, 50], ⟨39, true, (429521/1000000)⟩⟩, ⟨.polynomial 66, [109, 7, 93], ⟨15, true, (352489/1000000)⟩⟩]
def state77 : List Endpoint := [⟨15, true, (352489/1000000)⟩, ⟨39, true, (429521/1000000)⟩, ⟨37, true, (396931/1000000)⟩, ⟨367, true, (33601/250000)⟩, ⟨279, true, (18137/100000)⟩, ⟨127, true, (118283/500000)⟩, ⟨247, false, (299239/500000)⟩, ⟨67, true, (169527/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 106, [107, 22, 3], ⟨237, true, (329179/1000000)⟩⟩, ⟨.polynomial 0, [106, 105, 13], ⟨245, true, (455429/1000000)⟩⟩, ⟨.polynomial 87, [107, 19, 29], ⟨124, true, (589031/1000000)⟩⟩, ⟨.polynomial 88, [108, 25, 29], ⟨247, true, (477761/1000000)⟩⟩, ⟨.polynomial 1, [0, 8, 99], ⟨249, true, (752131/1000000)⟩⟩, ⟨.polynomial 1, [84, 1, 100], ⟨279, false, (152559/500000)⟩⟩, ⟨.polynomial 96, [54, 11, 100], ⟨125, true, (465283/1000000)⟩⟩, ⟨.polynomial 107, [24, 60, 54], ⟨128, true, (110813/250000)⟩⟩]
def state78 : List Endpoint := [⟨128, true, (110813/250000)⟩, ⟨125, true, (465283/1000000)⟩, ⟨279, false, (152559/500000)⟩, ⟨249, true, (752131/1000000)⟩, ⟨247, true, (477761/1000000)⟩, ⟨124, true, (589031/1000000)⟩, ⟨245, true, (455429/1000000)⟩, ⟨237, true, (329179/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 70, [30, 61, 28], ⟨278, true, (50763/125000)⟩⟩, ⟨.polynomial 71, [62, 25, 28], ⟨289, true, (129789/250000)⟩⟩, ⟨.polynomial 2, [21, 54, 105], ⟨349, true, (485639/1000000)⟩⟩, ⟨.polynomial 5, [53, 67, 125, 6, 91], ⟨29, true, (32397/250000)⟩⟩, ⟨.polynomial 100, [9, 116, 117, 5, 93], ⟨126, true, (142103/1000000)⟩⟩, ⟨.polynomial 13, [42, 74, 77, 113, 101], ⟨138, true, (14731/62500)⟩⟩, ⟨.polynomial 89, [117, 0, 115, 114, 42], ⟨358, true, (909/8000)⟩⟩, ⟨.polynomial 14, [61, 46, 10, 116, 90], ⟨248, true, (86273/500000)⟩⟩]
def state79 : List Endpoint := [⟨248, true, (86273/500000)⟩, ⟨358, true, (909/8000)⟩, ⟨138, true, (14731/62500)⟩, ⟨126, true, (142103/1000000)⟩, ⟨29, true, (32397/250000)⟩, ⟨349, true, (485639/1000000)⟩, ⟨289, true, (129789/250000)⟩, ⟨278, true, (50763/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨248, true, (86273/500000)⟩, ⟨358, true, (909/8000)⟩, ⟨138, true, (14731/62500)⟩, ⟨126, true, (142103/1000000)⟩, ⟨29, true, (32397/250000)⟩, ⟨349, true, (485639/1000000)⟩, ⟨289, true, (129789/250000)⟩, ⟨278, true, (50763/125000)⟩, ⟨128, true, (110813/250000)⟩, ⟨125, true, (465283/1000000)⟩, ⟨279, false, (152559/500000)⟩, ⟨249, true, (752131/1000000)⟩, ⟨247, true, (477761/1000000)⟩, ⟨124, true, (589031/1000000)⟩, ⟨245, true, (455429/1000000)⟩, ⟨237, true, (329179/1000000)⟩, ⟨15, true, (352489/1000000)⟩, ⟨39, true, (429521/1000000)⟩, ⟨37, true, (396931/1000000)⟩, ⟨127, true, (118283/500000)⟩, ⟨247, false, (299239/500000)⟩, ⟨379, false, (253859/1000000)⟩, ⟨378, true, (22051/125000)⟩, ⟨269, false, (55969/200000)⟩, ⟨689, false, (501751/1000000)⟩, ⟨146, false, (35957/62500)⟩, ⟨69, true, (101953/500000)⟩, ⟨678, true, (104999/500000)⟩, ⟨16, true, (78947/500000)⟩, ⟨267, true, (4071/40000)⟩, ⟨156, true, (401913/1000000)⟩, ⟨569, true, (349011/1000000)⟩, ⟨469, true, (251517/500000)⟩, ⟨146, true, (177753/500000)⟩, ⟨134, false, (356611/500000)⟩, ⟨13, true, (351751/1000000)⟩, ⟨468, true, (85647/500000)⟩, ⟨489, true, (55347/125000)⟩, ⟨145, true, (143389/500000)⟩, ⟨59, true, (333887/1000000)⟩, ⟨49, true, (479337/1000000)⟩, ⟨24, true, (347819/1000000)⟩, ⟨89, true, (443681/1000000)⟩, ⟨379, true, (29409/250000)⟩, ⟨48, true, (76973/250000)⟩, ⟨234, true, (40513/250000)⟩, ⟨257, true, (135717/1000000)⟩, ⟨346, true, (174707/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨356, false, (26181/50000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨135, false, (865753/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (43973089683/100000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 29, 30, 31, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 56, 57, 58, 59, 60, 61, 62, 64, 67, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 74, [13, 37, 0, 78, 61], ⟨148, true, (35273/100000)⟩⟩, ⟨.polynomial 75, [36, 39, 17, 85, 57], ⟨14, true, (295551/1000000)⟩⟩, ⟨.polynomial 90, [88, 33, 87, 34, 53], ⟨269, true, (78611/500000)⟩⟩, ⟨.polynomial 90, [89, 34, 88, 35, 26], ⟨456, true, (283157/1000000)⟩⟩, ⟨.polynomial 108, [19, 81, 16, 47, 14], ⟨347, true, (284531/1000000)⟩⟩, ⟨.polynomial 101, [17, 81, 51, 84, 64], ⟨457, true, (2567/25000)⟩⟩, ⟨.polynomial 17, [18, 79, 13, 83, 16], ⟨478, true, (134701/500000)⟩⟩, ⟨.polynomial 102, [53, 80, 14, 82, 17], ⟨578, true, (165147/1000000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (165147/1000000)⟩, ⟨478, true, (134701/500000)⟩, ⟨457, true, (2567/25000)⟩, ⟨347, true, (284531/1000000)⟩, ⟨456, true, (283157/1000000)⟩, ⟨269, true, (78611/500000)⟩, ⟨14, true, (295551/1000000)⟩, ⟨148, true, (35273/100000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 18, [56, 45, 50, 91, 76], ⟨389, true, (32149/125000)⟩⟩, ⟨.polynomial 19, [13, 87, 99, 20, 76], ⟨129, true, (15837/125000)⟩⟩, ⟨.polynomial 98, [27, 88, 100, 15, 77], ⟨139, true, (7881/40000)⟩⟩, ⟨.polynomial 20, [1, 48, 17, 89, 72], ⟨189, true, (114709/500000)⟩⟩, ⟨.polynomial 21, [23, 85, 18, 89, 65], ⟨279, true, (5749/31250)⟩⟩, ⟨.polynomial 26, [13, 39, 50, 107, 24, 102, 71], ⟨46, true, (167043/1000000)⟩⟩, ⟨.polynomial 92, [96, 100, 44, 59, 95, 28, 76], ⟨356, true, (89801/500000)⟩⟩, ⟨.polynomial 118, [95, 109, 54, 101, 55, 100, 38], ⟨45, true, (150581/500000)⟩⟩]
def state81 : List Endpoint := [⟨45, true, (150581/500000)⟩, ⟨356, true, (89801/500000)⟩, ⟨46, true, (167043/1000000)⟩, ⟨279, true, (5749/31250)⟩, ⟨189, true, (114709/500000)⟩, ⟨139, true, (7881/40000)⟩, ⟨129, true, (15837/125000)⟩, ⟨389, true, (32149/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 114, [99, 13, 53, 104, 7, 102, 73], ⟨268, true, (97071/1000000)⟩⟩, ⟨.polynomial 78, [53, 6, 54, 98, 49, 19, 51], ⟨689, true, (27129/100000)⟩⟩, ⟨.polynomial 78, [42, 52, 54, 7, 55, 99, 50], ⟨138, false, (562453/1000000)⟩⟩, ⟨.polynomial 33, [97, 107, 9, 66, 30, 100, 81], ⟨369, true, (135121/1000000)⟩⟩, ⟨.polynomial 34, [20, 0, 57, 108, 31, 69, 78], ⟨346, true, (89703/500000)⟩⟩, ⟨.polynomial 79, [114, 20, 22, 19, 69, 59, 55], ⟨58, true, (217047/500000)⟩⟩, ⟨.polynomial 115, [31, 8, 38, 108, 117, 18, 47], ⟨25, true, (29731/125000)⟩⟩, ⟨.polynomial 109, [118, 55, 13, 9, 113, 109, 48], ⟨29, true, (8321/62500)⟩⟩]
def state82 : List Endpoint := [⟨29, true, (8321/62500)⟩, ⟨25, true, (29731/125000)⟩, ⟨58, true, (217047/500000)⟩, ⟨346, true, (89703/500000)⟩, ⟨369, true, (135121/1000000)⟩, ⟨138, false, (562453/1000000)⟩, ⟨689, true, (27129/100000)⟩, ⟨268, true, (97071/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 80, [1, 103, 40, 36, 119, 18, 84], ⟨47, true, (1951/8000)⟩⟩, ⟨.polynomial 116, [118, 102, 116, 30, 43, 105, 92], ⟨357, true, (39249/250000)⟩⟩, ⟨.polynomial 39, [67, 101, 37, 117, 2, 20, 93], ⟨257, true, (138473/1000000)⟩⟩, ⟨.polynomial 81, [28, 55, 5, 108, 75, 57, 97], ⟨168, true, (52721/250000)⟩⟩, ⟨.polynomial 119, [111, 54, 72, 8, 76, 60, 52], ⟨34, true, (107669/250000)⟩⟩, ⟨.polynomial 93, [112, 26, 29, 9, 116, 61, 53], ⟨234, true, (33769/200000)⟩⟩, ⟨.polynomial 42, [43, 103, 108, 37, 20, 23, 91], ⟨178, true, (23087/100000)⟩⟩, ⟨.polynomial 82, [2, 105, 29, 74, 66, 108, 65], ⟨79, true, (15077/100000)⟩⟩]
def state83 : List Endpoint := [⟨79, true, (15077/100000)⟩, ⟨178, true, (23087/100000)⟩, ⟨234, true, (33769/200000)⟩, ⟨34, true, (107669/250000)⟩, ⟨168, true, (52721/250000)⟩, ⟨257, true, (138473/1000000)⟩, ⟨357, true, (39249/250000)⟩, ⟨47, true, (1951/8000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨79, true, (15077/100000)⟩, ⟨178, true, (23087/100000)⟩, ⟨234, true, (33769/200000)⟩, ⟨34, true, (107669/250000)⟩, ⟨168, true, (52721/250000)⟩, ⟨257, true, (138473/1000000)⟩, ⟨357, true, (39249/250000)⟩, ⟨47, true, (1951/8000)⟩, ⟨29, true, (8321/62500)⟩, ⟨346, true, (89703/500000)⟩, ⟨369, true, (135121/1000000)⟩, ⟨138, false, (562453/1000000)⟩, ⟨689, true, (27129/100000)⟩, ⟨268, true, (97071/1000000)⟩, ⟨45, true, (150581/500000)⟩, ⟨356, true, (89801/500000)⟩, ⟨46, true, (167043/1000000)⟩, ⟨279, true, (5749/31250)⟩, ⟨189, true, (114709/500000)⟩, ⟨129, true, (15837/125000)⟩, ⟨389, true, (32149/125000)⟩, ⟨578, true, (165147/1000000)⟩, ⟨478, true, (134701/500000)⟩, ⟨457, true, (2567/25000)⟩, ⟨347, true, (284531/1000000)⟩, ⟨456, true, (283157/1000000)⟩, ⟨269, true, (78611/500000)⟩, ⟨14, true, (295551/1000000)⟩, ⟨248, true, (86273/500000)⟩, ⟨358, true, (909/8000)⟩, ⟨126, true, (142103/1000000)⟩, ⟨128, true, (110813/250000)⟩, ⟨279, false, (152559/500000)⟩, ⟨247, true, (477761/1000000)⟩, ⟨124, true, (589031/1000000)⟩, ⟨15, true, (352489/1000000)⟩, ⟨127, true, (118283/500000)⟩, ⟨247, false, (299239/500000)⟩, ⟨379, false, (253859/1000000)⟩, ⟨378, true, (22051/125000)⟩, ⟨678, true, (104999/500000)⟩, ⟨267, true, (4071/40000)⟩, ⟨146, true, (177753/500000)⟩, ⟨134, false, (356611/500000)⟩, ⟨13, true, (351751/1000000)⟩, ⟨489, true, (55347/125000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨356, false, (26181/50000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨235, false, (11588/15625)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 40, 42, 44, 45, 48, 51, 52, 53, 54, 59, 61, 65, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 83, [3, 70, 80, 0, 46, 74, 38], ⟨48, true, (13051/40000)⟩⟩, ⟨.polynomial 83, [4, 71, 81, 1, 47, 75, 66], ⟨379, true, (119571/1000000)⟩⟩, ⟨.polynomial 94, [36, 72, 33, 76, 30, 73, 34], ⟨148, true, (5738/15625)⟩⟩, ⟨.polynomial 103, [6, 21, 30, 23, 47, 48, 46], ⟨89, true, (463481/1000000)⟩⟩, ⟨.polynomial 46, [94, 20, 86], ⟨24, true, (353043/1000000)⟩⟩, ⟨.polynomial 47, [93, 21, 14], ⟨34, true, (439449/1000000)⟩⟩, ⟨.polynomial 49, [13, 6, 80], ⟨49, true, (97529/200000)⟩⟩, ⟨.polynomial 51, [94, 7, 79], ⟨59, true, (33677/100000)⟩⟩]
def state84 : List Endpoint := [⟨59, true, (33677/100000)⟩, ⟨49, true, (97529/200000)⟩, ⟨34, true, (439449/1000000)⟩, ⟨24, true, (353043/1000000)⟩, ⟨89, true, (463481/1000000)⟩, ⟨148, true, (5738/15625)⟩, ⟨379, true, (119571/1000000)⟩, ⟨48, true, (13051/40000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 52, [92, 34, 18], ⟨239, true, (385343/1000000)⟩⟩, ⟨.polynomial 53, [91, 90, 34], ⟨245, true, (469157/1000000)⟩⟩, ⟨.polynomial 95, [92, 40, 52], ⟨124, true, (590609/1000000)⟩⟩, ⟨.polynomial 120, [93, 69, 37], ⟨469, false, (625657/1000000)⟩⟩, ⟨.polynomial 54, [45, 29, 86], ⟨249, true, (754729/1000000)⟩⟩, ⟨.polynomial 104, [18, 49, 86], ⟨125, true, (468039/1000000)⟩⟩, ⟨.polynomial 56, [19, 31, 86], ⟨259, true, (415441/1000000)⟩⟩, ⟨.polynomial 84, [45, 28, 19], ⟨128, true, (225029/500000)⟩⟩]
def state85 : List Endpoint := [⟨128, true, (225029/500000)⟩, ⟨259, true, (415441/1000000)⟩, ⟨125, true, (468039/1000000)⟩, ⟨249, true, (754729/1000000)⟩, ⟨469, false, (625657/1000000)⟩, ⟨124, true, (590609/1000000)⟩, ⟨245, true, (469157/1000000)⟩, ⟨239, true, (385343/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 117, [57, 29, 56], ⟨278, true, (102211/250000)⟩⟩, ⟨.polynomial 57, [30, 43, 29], ⟨289, true, (525583/1000000)⟩⟩, ⟨.polynomial 111, [42, 16, 92], ⟨349, true, (248551/500000)⟩⟩, ⟨.polynomial 105, [42, 95, 92], ⟨145, true, (7217/25000)⟩⟩, ⟨.polynomial 58, [42, 94, 90], ⟨489, true, (227701/500000)⟩⟩, ⟨.polynomial 59, [94, 42, 22], ⟨158, true, (489017/1000000)⟩⟩, ⟨.polynomial 85, [43, 94, 92], ⟨589, true, (351147/1000000)⟩⟩, ⟨.polynomial 121, [48, 71], ⟨345, true, (138223/1000000)⟩⟩]
def state86 : List Endpoint := [⟨345, true, (138223/1000000)⟩, ⟨589, true, (351147/1000000)⟩, ⟨158, true, (489017/1000000)⟩, ⟨489, true, (227701/500000)⟩, ⟨145, true, (7217/25000)⟩, ⟨349, true, (248551/500000)⟩, ⟨289, true, (525583/1000000)⟩, ⟨278, true, (102211/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 112, [3, 12], ⟨468, true, (88441/500000)⟩⟩, ⟨.polynomial 86, [60], ⟨13, true, (352489/1000000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (17783/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [96, 40, 112, 117, 54, 16, 24], ⟨146, true, (90287/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 41, 113, 118, 35, 61, 50], ⟨467, true, (11611/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [98, 42, 114, 119, 22, 16, 8], ⟨469, true, (514961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [99, 43, 115, 120, 22, 15, 7], ⟨569, true, (353413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [97, 78, 116, 119, 66, 110, 9], ⟨156, true, (202393/500000)⟩⟩]
def state87 : List Endpoint := [⟨156, true, (202393/500000)⟩, ⟨569, true, (353413/1000000)⟩, ⟨469, true, (514961/1000000)⟩, ⟨467, true, (11611/40000)⟩, ⟨146, true, (90287/250000)⟩, ⟨134, false, (17783/25000)⟩, ⟨13, true, (352489/1000000)⟩, ⟨468, true, (88441/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [95, 104, 32, 119, 122, 113, 58], ⟨267, true, (102207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [95, 48, 114, 117, 124, 7, 68], ⟨16, true, (158079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [95, 112, 64, 118, 17, 73, 35], ⟨678, true, (108771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [96, 113, 65, 119, 17, 55, 53], ⟨689, true, (138983/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [96, 61, 117, 118, 44, 29, 28], ⟨69, true, (208363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [97, 62, 118, 119, 26, 23], ⟨126, true, (142687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [98, 63, 119, 120, 25, 23], ⟨269, true, (78859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,5, true⟩, [99, 64, 120, 121, 101, 15], ⟨356, false, (130771/250000)⟩⟩]
def state88 : List Endpoint := [⟨356, false, (130771/250000)⟩, ⟨269, true, (78859/500000)⟩, ⟨126, true, (142687/1000000)⟩, ⟨69, true, (208363/1000000)⟩, ⟨689, true, (138983/500000)⟩, ⟨678, true, (108771/500000)⟩, ⟨16, true, (158079/1000000)⟩, ⟨267, true, (102207/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨356, false, (130771/250000)⟩, ⟨269, true, (78859/500000)⟩, ⟨126, true, (142687/1000000)⟩, ⟨69, true, (208363/1000000)⟩, ⟨689, true, (138983/500000)⟩, ⟨678, true, (108771/500000)⟩, ⟨16, true, (158079/1000000)⟩, ⟨267, true, (102207/1000000)⟩, ⟨156, true, (202393/500000)⟩, ⟨569, true, (353413/1000000)⟩, ⟨469, true, (514961/1000000)⟩, ⟨467, true, (11611/40000)⟩, ⟨146, true, (90287/250000)⟩, ⟨134, false, (17783/25000)⟩, ⟨13, true, (352489/1000000)⟩, ⟨468, true, (88441/500000)⟩, ⟨345, true, (138223/1000000)⟩, ⟨589, true, (351147/1000000)⟩, ⟨489, true, (227701/500000)⟩, ⟨349, true, (248551/500000)⟩, ⟨128, true, (225029/500000)⟩, ⟨124, true, (590609/1000000)⟩, ⟨245, true, (469157/1000000)⟩, ⟨239, true, (385343/1000000)⟩, ⟨59, true, (33677/100000)⟩, ⟨49, true, (97529/200000)⟩, ⟨34, true, (439449/1000000)⟩, ⟨24, true, (353043/1000000)⟩, ⟨89, true, (463481/1000000)⟩, ⟨379, true, (119571/1000000)⟩, ⟨48, true, (13051/40000)⟩, ⟨178, true, (23087/100000)⟩, ⟨234, true, (33769/200000)⟩, ⟨168, true, (52721/250000)⟩, ⟨257, true, (138473/1000000)⟩, ⟨357, true, (39249/250000)⟩, ⟨29, true, (8321/62500)⟩, ⟨346, true, (89703/500000)⟩, ⟨369, true, (135121/1000000)⟩, ⟨138, false, (562453/1000000)⟩, ⟨268, true, (97071/1000000)⟩, ⟨45, true, (150581/500000)⟩, ⟨279, true, (5749/31250)⟩, ⟨129, true, (15837/125000)⟩, ⟨389, true, (32149/125000)⟩, ⟨578, true, (165147/1000000)⟩, ⟨478, true, (134701/500000)⟩, ⟨358, true, (909/8000)⟩, ⟨247, true, (477761/1000000)⟩, ⟨15, true, (352489/1000000)⟩, ⟨247, false, (299239/500000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨456, false, (63/125)⟩, ⟨158, false, (24317069833/31250000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨358, false, (468833/1000000)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 44, 45, 46, 48, 49, 50, 51, 53, 54, 57, 59, 60, 61, 62, 69, 73, 75, 77, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [50, 11, 7, 85, 63, 79], ⟨146, false, (8971/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [51, 12, 8, 86, 60, 19, 74], ⟨689, false, (31123/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [64, 12, 3, 87, 64], ⟨269, false, (133959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [65, 13, 4, 88, 25, 83], ⟨456, true, (285709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [66, 81, 46, 52, 36, 23], ⟨347, true, (289079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 82, 47, 53, 91, 88, 49], ⟨378, true, (1141/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [68, 83, 48, 54, 29, 64], ⟨379, false, (245167/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 82, 36, 42, 21, 56, 96], ⟨17, true, (10461/62500)⟩⟩]
def state89 : List Endpoint := [⟨17, true, (10461/62500)⟩, ⟨379, false, (245167/1000000)⟩, ⟨378, true, (1141/6250)⟩, ⟨347, true, (289079/1000000)⟩, ⟨456, true, (285709/1000000)⟩, ⟨269, false, (133959/500000)⟩, ⟨689, false, (31123/62500)⟩, ⟨146, false, (8971/15625)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 81, 85, 54, 29, 28, 51], ⟨127, true, (120311/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [64, 82, 86, 55, 46, 61, 47], ⟨367, true, (426/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,8, true⟩, [64, 41, 55, 86, 67, 49], ⟨378, false, (7304/15625)⟩⟩, ⟨.polynomial 65, [102, 14, 49], ⟨39, true, (109121/250000)⟩⟩, ⟨.polynomial 66, [102, 4, 88], ⟨15, true, (11043/31250)⟩⟩, ⟨.polynomial 106, [100, 20, 3], ⟨237, true, (331527/1000000)⟩⟩, ⟨.polynomial 0, [99, 98, 10], ⟨245, true, (471709/1000000)⟩⟩, ⟨.polynomial 87, [100, 17, 27], ⟨124, true, (119367/200000)⟩⟩]
def state90 : List Endpoint := [⟨124, true, (119367/200000)⟩, ⟨245, true, (471709/1000000)⟩, ⟨237, true, (331527/1000000)⟩, ⟨15, true, (11043/31250)⟩, ⟨39, true, (109121/250000)⟩, ⟨378, false, (7304/15625)⟩, ⟨367, true, (426/3125)⟩, ⟨127, true, (120311/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 88, [101, 23, 27], ⟨247, true, (242741/500000)⟩⟩, ⟨.polynomial 122, [102, 18, 27], ⟨249, true, (765679/1000000)⟩⟩, ⟨.polynomial 1, [80, 1, 95], ⟨279, false, (297397/1000000)⟩⟩, ⟨.polynomial 96, [53, 10, 95], ⟨125, true, (94419/200000)⟩⟩, ⟨.polynomial 107, [22, 60, 53], ⟨128, true, (225321/500000)⟩⟩, ⟨.polynomial 70, [28, 61, 26], ⟨278, true, (20841/50000)⟩⟩, ⟨.polynomial 71, [62, 23, 26], ⟨289, true, (106551/200000)⟩⟩, ⟨.polynomial 2, [18, 52, 100], ⟨349, true, (10033/20000)⟩⟩]
def state91 : List Endpoint := [⟨349, true, (10033/20000)⟩, ⟨289, true, (106551/200000)⟩, ⟨278, true, (20841/50000)⟩, ⟨128, true, (225321/500000)⟩, ⟨125, true, (94419/200000)⟩, ⟨279, false, (297397/1000000)⟩, ⟨249, true, (765679/1000000)⟩, ⟨247, true, (242741/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 123, [50, 11, 38, 65, 94], ⟨14, true, (75497/250000)⟩⟩, ⟨.polynomial 100, [9, 109, 110, 5, 89], ⟨126, true, (144073/1000000)⟩⟩, ⟨.polynomial 13, [40, 73, 77, 108, 96], ⟨138, true, (14747/62500)⟩⟩, ⟨.polynomial 89, [43, 0, 110, 109, 40], ⟨358, true, (3603/31250)⟩⟩, ⟨.polynomial 14, [60, 46, 10, 111, 86], ⟨248, true, (90169/500000)⟩⟩, ⟨.polynomial 90, [114, 38, 113, 39, 82], ⟨269, true, (32047/200000)⟩⟩, ⟨.polynomial 90, [115, 39, 114, 40, 27], ⟨456, true, (30143/100000)⟩⟩, ⟨.polynomial 108, [17, 108, 14, 60, 12], ⟨347, true, (59773/200000)⟩⟩]
def state92 : List Endpoint := [⟨347, true, (59773/200000)⟩, ⟨456, true, (30143/100000)⟩, ⟨269, true, (32047/200000)⟩, ⟨248, true, (90169/500000)⟩, ⟨358, true, (3603/31250)⟩, ⟨138, true, (14747/62500)⟩, ⟨126, true, (144073/1000000)⟩, ⟨14, true, (75497/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨347, true, (59773/200000)⟩, ⟨456, true, (30143/100000)⟩, ⟨269, true, (32047/200000)⟩, ⟨248, true, (90169/500000)⟩, ⟨358, true, (3603/31250)⟩, ⟨138, true, (14747/62500)⟩, ⟨126, true, (144073/1000000)⟩, ⟨14, true, (75497/250000)⟩, ⟨349, true, (10033/20000)⟩, ⟨289, true, (106551/200000)⟩, ⟨278, true, (20841/50000)⟩, ⟨128, true, (225321/500000)⟩, ⟨125, true, (94419/200000)⟩, ⟨279, false, (297397/1000000)⟩, ⟨249, true, (765679/1000000)⟩, ⟨247, true, (242741/500000)⟩, ⟨124, true, (119367/200000)⟩, ⟨245, true, (471709/1000000)⟩, ⟨237, true, (331527/1000000)⟩, ⟨15, true, (11043/31250)⟩, ⟨39, true, (109121/250000)⟩, ⟨378, false, (7304/15625)⟩, ⟨127, true, (120311/500000)⟩, ⟨379, false, (245167/1000000)⟩, ⟨378, true, (1141/6250)⟩, ⟨269, false, (133959/500000)⟩, ⟨689, false, (31123/62500)⟩, ⟨146, false, (8971/15625)⟩, ⟨356, false, (130771/250000)⟩, ⟨69, true, (208363/1000000)⟩, ⟨678, true, (108771/500000)⟩, ⟨16, true, (158079/1000000)⟩, ⟨267, true, (102207/1000000)⟩, ⟨156, true, (202393/500000)⟩, ⟨469, true, (514961/1000000)⟩, ⟨146, true, (90287/250000)⟩, ⟨134, false, (17783/25000)⟩, ⟨13, true, (352489/1000000)⟩, ⟨468, true, (88441/500000)⟩, ⟨589, true, (351147/1000000)⟩, ⟨489, true, (227701/500000)⟩, ⟨59, true, (33677/100000)⟩, ⟨49, true, (97529/200000)⟩, ⟨24, true, (353043/1000000)⟩, ⟨89, true, (463481/1000000)⟩, ⟨379, true, (119571/1000000)⟩, ⟨48, true, (13051/40000)⟩, ⟨257, true, (138473/1000000)⟩, ⟨29, true, (8321/62500)⟩, ⟨346, true, (89703/500000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 30, 31, 32, 35, 37, 38, 39, 40, 42, 44, 45, 46, 47, 49, 50, 56, 57, 59, 60, 61, 62, 66, 68, 69, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 124, [18, 71, 47, 45, 13], ⟨357, true, (159347/1000000)⟩⟩, ⟨.polynomial 101, [16, 73, 48, 76, 57], ⟨457, true, (52217/500000)⟩⟩, ⟨.polynomial 17, [17, 71, 12, 75, 15], ⟨478, true, (282161/1000000)⟩⟩, ⟨.polynomial 102, [50, 72, 13, 74, 16], ⟨578, true, (173647/1000000)⟩⟩, ⟨.polynomial 18, [54, 44, 48, 83, 68], ⟨389, true, (132743/500000)⟩⟩, ⟨.polynomial 19, [53, 79, 90, 19, 68], ⟨129, true, (129383/1000000)⟩⟩, ⟨.polynomial 98, [26, 80, 91, 14, 69], ⟨139, true, (201123/1000000)⟩⟩, ⟨.polynomial 20, [1, 47, 16, 81, 65], ⟨189, true, (236973/1000000)⟩⟩]
def state93 : List Endpoint := [⟨189, true, (236973/1000000)⟩, ⟨139, true, (201123/1000000)⟩, ⟨129, true, (129383/1000000)⟩, ⟨389, true, (132743/500000)⟩, ⟨578, true, (173647/1000000)⟩, ⟨478, true, (282161/1000000)⟩, ⟨457, true, (52217/500000)⟩, ⟨357, true, (159347/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 21, [22, 77, 17, 81, 60], ⟨279, true, (23487/125000)⟩⟩, ⟨.polynomial 26, [12, 38, 49, 98, 23, 93, 64], ⟨46, true, (172553/1000000)⟩⟩, ⟨.polynomial 125, [49, 53, 54, 27, 51, 13, 68], ⟨58, true, (230243/500000)⟩⟩, ⟨.polynomial 118, [87, 100, 52, 92, 53, 91, 36], ⟨45, true, (159227/500000)⟩⟩, ⟨.polynomial 114, [91, 14, 52, 95, 7, 93, 66], ⟨268, true, (49891/500000)⟩⟩, ⟨.polynomial 78, [51, 6, 53, 90, 47, 18, 49], ⟨689, true, (280371/1000000)⟩⟩, ⟨.polynomial 33, [88, 97, 8, 63, 28, 91, 73], ⟨369, true, (137797/1000000)⟩⟩, ⟨.polynomial 34, [18, 0, 55, 98, 29, 66, 70], ⟨346, true, (46101/250000)⟩⟩]
def state94 : List Endpoint := [⟨346, true, (46101/250000)⟩, ⟨369, true, (137797/1000000)⟩, ⟨689, true, (280371/1000000)⟩, ⟨268, true, (49891/500000)⟩, ⟨45, true, (159227/500000)⟩, ⟨58, true, (230243/500000)⟩, ⟨46, true, (172553/1000000)⟩, ⟨279, true, (23487/125000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 115, [28, 6, 35, 97, 106, 17, 43], ⟨25, true, (61987/250000)⟩⟩, ⟨.polynomial 109, [107, 51, 11, 7, 102, 98, 44], ⟨29, true, (68681/500000)⟩⟩, ⟨.polynomial 80, [1, 93, 37, 33, 108, 16, 75], ⟨47, true, (249061/1000000)⟩⟩, ⟨.polynomial 39, [62, 90, 33, 105, 1, 17, 82], ⟨257, true, (35341/250000)⟩⟩, ⟨.polynomial 81, [24, 51, 9, 97, 70, 53, 86], ⟨168, true, (107537/500000)⟩⟩, ⟨.polynomial 119, [100, 50, 67, 6, 71, 55, 47], ⟨34, true, (448927/1000000)⟩⟩, ⟨.polynomial 93, [101, 24, 25, 7, 104, 56, 48], ⟨234, true, (176001/1000000)⟩⟩, ⟨.polynomial 42, [39, 92, 97, 33, 17, 20, 81], ⟨178, true, (3716/15625)⟩⟩]
def state95 : List Endpoint := [⟨178, true, (3716/15625)⟩, ⟨234, true, (176001/1000000)⟩, ⟨34, true, (448927/1000000)⟩, ⟨168, true, (107537/500000)⟩, ⟨257, true, (35341/250000)⟩, ⟨47, true, (249061/1000000)⟩, ⟨29, true, (68681/500000)⟩, ⟨25, true, (61987/250000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 82, [2, 94, 31, 69, 61, 97, 60], ⟨79, true, (77771/500000)⟩⟩, ⟨.polynomial 83, [3, 94, 104, 0, 75, 98, 48], ⟨48, true, (21661/62500)⟩⟩, ⟨.polynomial 83, [4, 95, 105, 1, 76, 99, 90], ⟨379, true, (61331/500000)⟩⟩, ⟨.polynomial 94, [43, 96, 38, 100, 30, 97, 40], ⟨148, true, (191977/500000)⟩⟩, ⟨.polynomial 103, [6, 20, 35, 23, 65, 68, 64], ⟨89, true, (487939/1000000)⟩⟩, ⟨.polynomial 46, [118, 19, 110], ⟨24, true, (358553/1000000)⟩⟩, ⟨.polynomial 47, [117, 20, 14], ⟨34, true, (449957/1000000)⟩⟩, ⟨.polynomial 49, [12, 6, 104], ⟨49, true, (497603/1000000)⟩⟩]
def state96 : List Endpoint := [⟨49, true, (497603/1000000)⟩, ⟨34, true, (449957/1000000)⟩, ⟨24, true, (358553/1000000)⟩, ⟨89, true, (487939/1000000)⟩, ⟨148, true, (191977/500000)⟩, ⟨379, true, (61331/500000)⟩, ⟨48, true, (21661/62500)⟩, ⟨79, true, (77771/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨49, true, (497603/1000000)⟩, ⟨34, true, (449957/1000000)⟩, ⟨24, true, (358553/1000000)⟩, ⟨89, true, (487939/1000000)⟩, ⟨148, true, (191977/500000)⟩, ⟨379, true, (61331/500000)⟩, ⟨48, true, (21661/62500)⟩, ⟨79, true, (77771/500000)⟩, ⟨178, true, (3716/15625)⟩, ⟨234, true, (176001/1000000)⟩, ⟨168, true, (107537/500000)⟩, ⟨257, true, (35341/250000)⟩, ⟨47, true, (249061/1000000)⟩, ⟨29, true, (68681/500000)⟩, ⟨346, true, (46101/250000)⟩, ⟨369, true, (137797/1000000)⟩, ⟨689, true, (280371/1000000)⟩, ⟨268, true, (49891/500000)⟩, ⟨45, true, (159227/500000)⟩, ⟨279, true, (23487/125000)⟩, ⟨189, true, (236973/1000000)⟩, ⟨129, true, (129383/1000000)⟩, ⟨389, true, (132743/500000)⟩, ⟨578, true, (173647/1000000)⟩, ⟨478, true, (282161/1000000)⟩, ⟨457, true, (52217/500000)⟩, ⟨357, true, (159347/1000000)⟩, ⟨347, true, (59773/200000)⟩, ⟨456, true, (30143/100000)⟩, ⟨269, true, (32047/200000)⟩, ⟨126, true, (144073/1000000)⟩, ⟨14, true, (75497/250000)⟩, ⟨247, true, (242741/500000)⟩, ⟨15, true, (11043/31250)⟩, ⟨378, false, (7304/15625)⟩, ⟨127, true, (120311/500000)⟩, ⟨379, false, (245167/1000000)⟩, ⟨378, true, (1141/6250)⟩, ⟨356, false, (130771/250000)⟩, ⟨678, true, (108771/500000)⟩, ⟨267, true, (102207/1000000)⟩, ⟨469, true, (514961/1000000)⟩, ⟨146, true, (90287/250000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (2533742273/3906250000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨38, false, (3082869601/5500000000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 47, 51, 53, 54, 55, 56, 60, 62, 64, 66, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 51, [78, 7, 64], ⟨59, true, (170771/500000)⟩⟩, ⟨.polynomial 52, [76, 30, 16], ⟨239, true, (48879/125000)⟩⟩, ⟨.polynomial 53, [76, 75, 30], ⟨245, true, (48743/100000)⟩⟩, ⟨.polynomial 95, [77, 33, 45], ⟨124, true, (598221/1000000)⟩⟩, ⟨.polynomial 120, [78, 33, 45], ⟨249, true, (192049/250000)⟩⟩, ⟨.polynomial 120, [79, 56, 34], ⟨469, false, (155661/250000)⟩⟩, ⟨.polynomial 54, [57, 25, 72], ⟨247, false, (594983/1000000)⟩⟩, ⟨.polynomial 104, [18, 42, 72], ⟨125, true, (237493/500000)⟩⟩]
def state97 : List Endpoint := [⟨125, true, (237493/500000)⟩, ⟨247, false, (594983/1000000)⟩, ⟨469, false, (155661/250000)⟩, ⟨249, true, (192049/250000)⟩, ⟨124, true, (598221/1000000)⟩, ⟨245, true, (48743/100000)⟩, ⟨239, true, (48879/125000)⟩, ⟨59, true, (170771/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 56, [19, 27, 72], ⟨259, true, (21113/50000)⟩⟩, ⟨.polynomial 84, [39, 26, 19], ⟨128, true, (458929/1000000)⟩⟩, ⟨.polynomial 117, [50, 27, 49], ⟨278, true, (419531/1000000)⟩⟩, ⟨.polynomial 57, [28, 40, 27], ⟨289, true, (135097/250000)⟩⟩, ⟨.polynomial 111, [39, 17, 78], ⟨349, true, (514527/1000000)⟩⟩, ⟨.polynomial 126, [47, 49, 75], ⟨389, false, (619623/1000000)⟩⟩, ⟨.polynomial 105, [39, 82, 79], ⟨145, true, (145217/500000)⟩⟩, ⟨.polynomial 58, [39, 81, 77], ⟨489, true, (468161/1000000)⟩⟩]
def state98 : List Endpoint := [⟨489, true, (468161/1000000)⟩, ⟨145, true, (145217/500000)⟩, ⟨389, false, (619623/1000000)⟩, ⟨349, true, (514527/1000000)⟩, ⟨289, true, (135097/250000)⟩, ⟨278, true, (419531/1000000)⟩, ⟨128, true, (458929/1000000)⟩, ⟨259, true, (21113/50000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 59, [81, 39, 24], ⟨158, true, (504471/1000000)⟩⟩, ⟨.polynomial 85, [40, 81, 79], ⟨589, true, (359647/1000000)⟩⟩, ⟨.polynomial 121, [46, 56], ⟨345, true, (147301/1000000)⟩⟩, ⟨.polynomial 112, [3, 13], ⟨468, true, (183217/1000000)⟩⟩, ⟨.polynomial 86, [53], ⟨13, true, (11043/31250)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (354783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 39, 98, 103, 53, 18, 26], ⟨146, true, (184817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 40, 99, 104, 35, 55, 47], ⟨467, true, (297269/1000000)⟩⟩]
def state99 : List Endpoint := [⟨467, true, (297269/1000000)⟩, ⟨146, true, (184817/500000)⟩, ⟨134, false, (354783/500000)⟩, ⟨13, true, (11043/31250)⟩, ⟨468, true, (183217/1000000)⟩, ⟨345, true, (147301/1000000)⟩, ⟨589, true, (359647/1000000)⟩, ⟨158, true, (504471/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 41, 100, 105, 24, 19, 8], ⟨469, true, (527477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [86, 42, 101, 106, 24, 16, 7], ⟨569, true, (179609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [84, 70, 102, 105, 59, 97, 9], ⟨156, true, (407943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [82, 91, 34, 105, 108, 100, 56], ⟨267, true, (102639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [82, 98, 58, 103, 17, 65, 36], ⟨678, true, (224459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 99, 59, 104, 17, 51, 49], ⟨689, true, (286809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [83, 58, 103, 104, 43, 30, 29], ⟨69, true, (53359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [84, 59, 104, 105, 27, 23], ⟨126, true, (144649/1000000)⟩⟩]
def state100 : List Endpoint := [⟨126, true, (144649/1000000)⟩, ⟨69, true, (53359/250000)⟩, ⟨689, true, (286809/1000000)⟩, ⟨678, true, (224459/1000000)⟩, ⟨267, true, (102639/1000000)⟩, ⟨156, true, (407943/1000000)⟩, ⟨569, true, (179609/500000)⟩, ⟨469, true, (527477/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨126, true, (144649/1000000)⟩, ⟨69, true, (53359/250000)⟩, ⟨689, true, (286809/1000000)⟩, ⟨678, true, (224459/1000000)⟩, ⟨267, true, (102639/1000000)⟩, ⟨156, true, (407943/1000000)⟩, ⟨569, true, (179609/500000)⟩, ⟨469, true, (527477/1000000)⟩, ⟨467, true, (297269/1000000)⟩, ⟨146, true, (184817/500000)⟩, ⟨134, false, (354783/500000)⟩, ⟨13, true, (11043/31250)⟩, ⟨468, true, (183217/1000000)⟩, ⟨345, true, (147301/1000000)⟩, ⟨489, true, (468161/1000000)⟩, ⟨389, false, (619623/1000000)⟩, ⟨349, true, (514527/1000000)⟩, ⟨289, true, (135097/250000)⟩, ⟨128, true, (458929/1000000)⟩, ⟨247, false, (594983/1000000)⟩, ⟨249, true, (192049/250000)⟩, ⟨124, true, (598221/1000000)⟩, ⟨245, true, (48743/100000)⟩, ⟨239, true, (48879/125000)⟩, ⟨34, true, (449957/1000000)⟩, ⟨24, true, (358553/1000000)⟩, ⟨89, true, (487939/1000000)⟩, ⟨379, true, (61331/500000)⟩, ⟨48, true, (21661/62500)⟩, ⟨234, true, (176001/1000000)⟩, ⟨257, true, (35341/250000)⟩, ⟨29, true, (68681/500000)⟩, ⟨346, true, (46101/250000)⟩, ⟨369, true, (137797/1000000)⟩, ⟨268, true, (49891/500000)⟩, ⟨45, true, (159227/500000)⟩, ⟨279, true, (23487/125000)⟩, ⟨129, true, (129383/1000000)⟩, ⟨478, true, (282161/1000000)⟩, ⟨357, true, (159347/1000000)⟩, ⟨247, true, (242741/500000)⟩, ⟨15, true, (11043/31250)⟩, ⟨38, true, (309177/1000000)⟩, ⟨368, true, (123177/1000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨289, false, (875879/1000000)⟩, ⟨127, false, (555638223091/1000000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨35, false, (865753/1000000)⟩, ⟨34, false, (811738316809/1000000000000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (531167/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 22, 25, 27, 28, 29, 30, 33, 34, 35, 37, 38, 41, 43, 45, 46, 47, 49, 50, 51, 53, 56, 58, 64, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 8, 4, 71, 20, 36], ⟨269, true, (5059/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [20, 9, 5, 72, 52, 66], ⟨146, false, (571751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [21, 10, 6, 73, 49, 16, 61], ⟨689, false, (24629/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [53, 10, 2, 74, 53], ⟨269, false, (127701/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,5, false⟩, [54, 11, 3, 75, 26, 70], ⟨456, true, (303417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [55, 68, 41, 45, 34, 21], ⟨347, true, (303879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [56, 69, 42, 46, 29, 52], ⟨379, false, (59331/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 68, 34, 46, 18, 48, 81], ⟨17, true, (33743/200000)⟩⟩]
def state101 : List Endpoint := [⟨17, true, (33743/200000)⟩, ⟨379, false, (59331/250000)⟩, ⟨347, true, (303879/1000000)⟩, ⟨456, true, (303417/1000000)⟩, ⟨269, false, (127701/500000)⟩, ⟨689, false, (24629/50000)⟩, ⟨146, false, (571751/1000000)⟩, ⟨269, true, (5059/31250)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [52, 67, 71, 46, 29, 26, 45], ⟨127, true, (244917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [53, 68, 72, 47, 29, 26], ⟨279, true, (37873/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 69, 73, 48, 42, 53, 43], ⟨367, true, (17307/125000)⟩⟩, ⟨.polynomial 65, [87, 12, 44], ⟨39, true, (444233/1000000)⟩⟩, ⟨.polynomial 66, [87, 4, 74], ⟨15, true, (70943/200000)⟩⟩, ⟨.polynomial 106, [85, 17, 2], ⟨237, true, (66819/200000)⟩⟩, ⟨.polynomial 0, [85, 84, 9], ⟨245, true, (489417/1000000)⟩⟩, ⟨.polynomial 87, [86, 15, 24], ⟨124, true, (607283/1000000)⟩⟩]
def state102 : List Endpoint := [⟨124, true, (607283/1000000)⟩, ⟨245, true, (489417/1000000)⟩, ⟨237, true, (66819/200000)⟩, ⟨15, true, (70943/200000)⟩, ⟨39, true, (444233/1000000)⟩, ⟨367, true, (17307/125000)⟩, ⟨279, true, (37873/200000)⟩, ⟨127, true, (244917/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 88, [87, 20, 24], ⟨247, true, (123227/250000)⟩⟩, ⟨.polynomial 122, [88, 16, 24], ⟨249, true, (156473/200000)⟩⟩, ⟨.polynomial 1, [68, 8, 81], ⟨247, false, (296757/500000)⟩⟩, ⟨.polynomial 1, [69, 2, 82], ⟨279, false, (289971/1000000)⟩⟩, ⟨.polynomial 96, [50, 11, 82], ⟨125, true, (479281/1000000)⟩⟩, ⟨.polynomial 70, [25, 55, 24], ⟨278, true, (1334/3125)⟩⟩, ⟨.polynomial 71, [56, 21, 24], ⟨289, true, (548479/1000000)⟩⟩, ⟨.polynomial 2, [17, 50, 86], ⟨349, true, (519541/1000000)⟩⟩]
def state103 : List Endpoint := [⟨349, true, (519541/1000000)⟩, ⟨289, true, (548479/1000000)⟩, ⟨278, true, (1334/3125)⟩, ⟨125, true, (479281/1000000)⟩, ⟨279, false, (289971/1000000)⟩, ⟨247, false, (296757/500000)⟩, ⟨249, true, (156473/200000)⟩, ⟨247, true, (123227/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 123, [48, 11, 35, 59, 80], ⟨14, true, (314339/1000000)⟩⟩, ⟨.polynomial 100, [9, 95, 96, 4, 77], ⟨126, true, (146449/1000000)⟩⟩, ⟨.polynomial 127, [97, 16, 8, 30, 7], ⟨269, true, (16497/100000)⟩⟩, ⟨.polynomial 9, [104, 96, 69, 40, 84], ⟨358, true, (116959/1000000)⟩⟩, ⟨.polynomial 13, [39, 0, 70, 96, 84], ⟨138, true, (237429/1000000)⟩⟩, ⟨.polynomial 90, [100, 35, 99, 36, 25], ⟨456, true, (322873/1000000)⟩⟩, ⟨.polynomial 124, [16, 91, 60, 57, 10], ⟨357, true, (3339/20000)⟩⟩, ⟨.polynomial 101, [14, 93, 61, 96, 79], ⟨457, true, (106161/1000000)⟩⟩]
def state104 : List Endpoint := [⟨457, true, (106161/1000000)⟩, ⟨357, true, (3339/20000)⟩, ⟨456, true, (322873/1000000)⟩, ⟨138, true, (237429/1000000)⟩, ⟨358, true, (116959/1000000)⟩, ⟨269, true, (16497/100000)⟩, ⟨126, true, (146449/1000000)⟩, ⟨14, true, (314339/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨457, true, (106161/1000000)⟩, ⟨357, true, (3339/20000)⟩, ⟨456, true, (322873/1000000)⟩, ⟨138, true, (237429/1000000)⟩, ⟨269, true, (16497/100000)⟩, ⟨126, true, (146449/1000000)⟩, ⟨14, true, (314339/1000000)⟩, ⟨349, true, (519541/1000000)⟩, ⟨289, true, (548479/1000000)⟩, ⟨278, true, (1334/3125)⟩, ⟨125, true, (479281/1000000)⟩, ⟨279, false, (289971/1000000)⟩, ⟨249, true, (156473/200000)⟩, ⟨247, true, (123227/250000)⟩, ⟨245, true, (489417/1000000)⟩, ⟨15, true, (70943/200000)⟩, ⟨39, true, (444233/1000000)⟩, ⟨379, false, (59331/250000)⟩, ⟨689, false, (24629/50000)⟩, ⟨146, false, (571751/1000000)⟩, ⟨69, true, (53359/250000)⟩, ⟨156, true, (407943/1000000)⟩, ⟨469, true, (527477/1000000)⟩, ⟨134, false, (354783/500000)⟩, ⟨13, true, (11043/31250)⟩, ⟨468, true, (183217/1000000)⟩, ⟨489, true, (468161/1000000)⟩, ⟨389, false, (619623/1000000)⟩, ⟨24, true, (358553/1000000)⟩, ⟨89, true, (487939/1000000)⟩, ⟨379, true, (61331/500000)⟩, ⟨48, true, (21661/62500)⟩, ⟨234, true, (176001/1000000)⟩, ⟨29, true, (68681/500000)⟩, ⟨346, true, (46101/250000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨349, false, (410617147819/500000000000)⟩, ⟨125, false, (12818680693/15625000000)⟩, ⟨249, false, (875879/1000000)⟩, ⟨124, false, (109188723053/125000000000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨49, false, (837457226401/1000000000000)⟩, ⟨48, false, (138541/200000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (531167/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 25, 29, 30, 33, 37, 39, 42, 43, 44, 46, 47, 57, 58, 59, 60, 61, 63, 64, 74, 76, 77, 78, 81, 82, 83, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 17, [13, 46, 9, 50, 11], ⟨478, true, (58999/200000)⟩⟩, ⟨.polynomial 18, [36, 27, 30, 56, 45], ⟨389, true, (8577/31250)⟩⟩, ⟨.polynomial 19, [35, 53, 62, 14, 45], ⟨129, true, (33161/250000)⟩⟩, ⟨.polynomial 98, [19, 54, 63, 10, 46], ⟨139, true, (51423/250000)⟩⟩, ⟨.polynomial 21, [16, 50, 12, 54, 40], ⟨279, true, (96293/500000)⟩⟩, ⟨.polynomial 91, [60, 25, 31, 67, 12, 64, 32], ⟨46, true, (4507/25000)⟩⟩, ⟨.polynomial 92, [60, 63, 27, 38, 59, 20, 47], ⟨356, true, (190853/1000000)⟩⟩, ⟨.polynomial 114, [62, 11, 33, 65, 5, 64, 45], ⟨268, true, (102779/1000000)⟩⟩]
def state105 : List Endpoint := [⟨268, true, (102779/1000000)⟩, ⟨356, true, (190853/1000000)⟩, ⟨46, true, (4507/25000)⟩, ⟨279, true, (96293/500000)⟩, ⟨139, true, (51423/250000)⟩, ⟨129, true, (33161/250000)⟩, ⟨389, true, (8577/31250)⟩, ⟨478, true, (58999/200000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 78, [33, 4, 34, 61, 30, 11, 31], ⟨689, true, (290971/1000000)⟩⟩, ⟨.polynomial 33, [60, 67, 6, 43, 21, 62, 50], ⟨369, true, (70501/500000)⟩⟩, ⟨.polynomial 115, [20, 4, 25, 67, 74, 12, 29], ⟨25, true, (130669/500000)⟩⟩, ⟨.polynomial 109, [75, 33, 8, 5, 71, 68, 30], ⟨29, true, (142749/1000000)⟩⟩, ⟨.polynomial 80, [1, 64, 27, 25, 76, 12, 51], ⟨47, true, (127389/500000)⟩⟩, ⟨.polynomial 39, [41, 61, 25, 74, 1, 13, 56], ⟨257, true, (28959/200000)⟩⟩, ⟨.polynomial 119, [69, 34, 45, 4, 49, 36, 32], ⟨34, true, (94117/200000)⟩⟩, ⟨.polynomial 82, [0, 62, 21, 45, 39, 65, 38], ⟨79, true, (40583/250000)⟩⟩]
def state106 : List Endpoint := [⟨79, true, (40583/250000)⟩, ⟨34, true, (94117/200000)⟩, ⟨257, true, (28959/200000)⟩, ⟨47, true, (127389/500000)⟩, ⟨29, true, (142749/1000000)⟩, ⟨25, true, (130669/500000)⟩, ⟨369, true, (70501/500000)⟩, ⟨689, true, (290971/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨79, true, (40583/250000)⟩, ⟨34, true, (94117/200000)⟩, ⟨257, true, (28959/200000)⟩, ⟨47, true, (127389/500000)⟩, ⟨369, true, (70501/500000)⟩, ⟨689, true, (290971/1000000)⟩, ⟨268, true, (102779/1000000)⟩, ⟨356, true, (190853/1000000)⟩, ⟨279, true, (96293/500000)⟩, ⟨478, true, (58999/200000)⟩, ⟨457, true, (106161/1000000)⟩, ⟨357, true, (3339/20000)⟩, ⟨456, true, (322873/1000000)⟩, ⟨269, true, (16497/100000)⟩, ⟨126, true, (146449/1000000)⟩, ⟨247, true, (123227/250000)⟩, ⟨15, true, (70943/200000)⟩, ⟨379, false, (59331/250000)⟩, ⟨469, true, (527477/1000000)⟩, ⟨38, true, (309177/1000000)⟩, ⟨489, false, (642663953089/1000000000000)⟩, ⟨359, false, (11588/15625)⟩, ⟨249, false, (875879/1000000)⟩, ⟨59, false, (2533742273/3906250000)⟩, ⟨48, false, (138541/200000)⟩, ⟨28, false, (114387337/220000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 6, 7, 8, 9, 11, 15, 16, 17, 18, 20, 21, 29, 31, 33, 38, 51, 52, 53, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 83, [1, 26, 33, 0, 19, 29, 17], ⟨48, true, (369177/1000000)⟩⟩, ⟨.polynomial 83, [2, 27, 34, 1, 20, 30, 25], ⟨379, true, (63241/500000)⟩⟩, ⟨.polynomial 128, [42, 39, 8], ⟨28, true, (288779/1000000)⟩⟩, ⟨.polynomial 51, [42, 3, 30], ⟨59, true, (87083/250000)⟩⟩, ⟨.polynomial 129, [40, 38, 11], ⟨235, true, (376853/1000000)⟩⟩, ⟨.polynomial 130, [41, 19, 37], ⟨123, true, (332449/1000000)⟩⟩, ⟨.polynomial 52, [42, 19, 10], ⟨239, true, (99743/250000)⟩⟩, ⟨.polynomial 53, [42, 41, 19], ⟨245, true, (508873/1000000)⟩⟩]
def state107 : List Endpoint := [⟨245, true, (508873/1000000)⟩, ⟨239, true, (99743/250000)⟩, ⟨123, true, (332449/1000000)⟩, ⟨235, true, (376853/1000000)⟩, ⟨59, true, (87083/250000)⟩, ⟨28, true, (288779/1000000)⟩, ⟨379, true, (63241/500000)⟩, ⟨48, true, (369177/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 120, [43, 21, 26], ⟨249, true, (785447/1000000)⟩⟩, ⟨.polynomial 54, [31, 17, 38], ⟨247, false, (590293/1000000)⟩⟩, ⟨.polynomial 56, [12, 18, 37], ⟨259, true, (430381/1000000)⟩⟩, ⟨.polynomial 57, [17, 24, 16], ⟨289, true, (1746/3125)⟩⟩, ⟨.polynomial 105, [22, 43, 40], ⟨145, true, (292161/1000000)⟩⟩, ⟨.polynomial 58, [22, 42, 39], ⟨489, true, (96199/200000)⟩⟩, ⟨.polynomial 86, [30], ⟨13, true, (70943/200000)⟩⟩, ⟨.polynomial 60, [2], ⟨134, false, (707839/1000000)⟩⟩]
def state108 : List Endpoint := [⟨134, false, (707839/1000000)⟩, ⟨13, true, (70943/200000)⟩, ⟨489, true, (96199/200000)⟩, ⟨145, true, (292161/1000000)⟩, ⟨289, true, (1746/3125)⟩, ⟨259, true, (430381/1000000)⟩, ⟨247, false, (590293/1000000)⟩, ⟨249, true, (785447/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 22, 53, 56, 19, 31, 25], ⟨467, true, (76141/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [40, 44, 17, 56, 57, 51, 30], ⟨267, true, (51659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [8, 1, 0, 53, 9, 26], ⟨269, true, (167817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 46, 17, 30, 4, 35, 57], ⟨17, true, (170453/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [40, 46, 49, 29, 11, 8], ⟨279, true, (97257/500000)⟩⟩]
def state109 : List Endpoint := [⟨279, true, (97257/500000)⟩, ⟨17, true, (170453/1000000)⟩, ⟨269, true, (167817/1000000)⟩, ⟨267, true, (51659/500000)⟩, ⟨467, true, (76141/250000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-94117/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-369177/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-87083/250000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-376853/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-99743/250000),[])]
def factor5 : Polynomial := [((491127/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-785447/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-430381/1000000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((707839/1000000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-96199/200000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((707839/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-167817/1000000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-58999/200000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-170453/1000000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-97257/500000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-76141/250000),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-123227/250000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-288779/1000000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-309177/1000000),[])]
def factor37 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-70943/200000),[])]
def factor38 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-70943/200000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-332449/1000000),[])]
def factor41 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state109, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (94117/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((94117/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (369177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((369177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (87083/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((87083/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (376853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((376853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (99743/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((99743/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (508873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((508873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (785447/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((785447/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (430381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((430381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (707839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((707839/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (96199/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((96199/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (292161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((292161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨269, true, (167817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((167817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (58999/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((58999/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (170453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((170453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (97257/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((97257/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (76141/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((76141/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (123227/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((123227/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (288779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((288779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (309177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((309177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (70943/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((70943/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (70943/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((70943/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (332449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((332449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((118807/500000),(65563/200000)), ((34893/200000),(206113/1000000)), ((166359/250000),(763743/1000000)), ((620509/1000000),(644971/1000000)), ((166359/250000),(85599/125000)), ((680469/1000000),(77067/100000)), ((145969/500000),(602241/1000000)), ((125391/1000000),(338149/1000000)), ((63727/200000),(33753/62500)), ((695983/1000000),(211911/250000)), ((940001/1000000),1), ((62833/250000),(352927/1000000)), ((34893/200000),(239071/1000000)), ((951439/1000000),1)]

def box0 : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(443701/1000000)), ((531167/1000000),(865753/1000000)), ((21689/40000),(865753/1000000)), ((531167/1000000),(800973/1000000)), ((2683/5000),(874609/1000000)), ((134077/500000),(635299/1000000)), ((125391/1000000),(441669/1000000)), ((240169/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((366149/500000),1), ((21631/125000),(7759/15625)), ((124121/1000000),(233741/500000)), ((151847/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(471699/1000000)⟩, ⟨1,3,true,(21689/40000)⟩, ⟨1,11,false,(7759/15625)⟩, ⟨2,12,false,(233741/500000)⟩, ⟨3,1,false,(4889/10000)⟩, ⟨4,1,false,(466781/1000000)⟩, ⟨5,1,false,(443701/1000000)⟩, ⟨5,4,false,(800973/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmppmppmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(443701/1000000)), ((531167/1000000),(865753/1000000)), ((599927/1000000),(105677/125000)), ((277251/500000),(800973/1000000)), ((2683/5000),(77067/100000)), ((134077/500000),(635299/1000000)), ((125391/1000000),(441669/1000000)), ((240169/1000000),(635299/1000000)), ((139629/250000),(874609/1000000)), ((366149/500000),1), ((21631/125000),(352927/1000000)), ((124121/1000000),(290901/1000000)), ((56047/62500),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(290901/1000000)⟩, ⟨6,13,true,(56047/62500)⟩, ⟨7,4,true,(277251/500000)⟩, ⟨8,3,false,(858983/1000000)⟩, ⟨9,3,true,(599927/1000000)⟩, ⟨9,11,false,(352927/1000000)⟩, ⟨10,3,false,(105677/125000)⟩, ⟨11,5,false,(77067/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(443701/1000000)), ((531167/1000000),(865753/1000000)), ((599927/1000000),(105677/125000)), ((277251/500000),(800973/1000000)), ((2683/5000),(77067/100000)), ((145969/500000),(302109/500000)), ((125391/1000000),(212273/500000)), ((63727/200000),(572883/1000000)), ((139629/250000),(211911/250000)), ((366149/500000),1), ((21631/125000),(352927/1000000)), ((124121/1000000),(290901/1000000)), ((56047/62500),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(302109/500000)⟩, ⟨12,7,false,(212273/500000)⟩, ⟨13,6,true,(145969/500000)⟩, ⟨14,8,false,(572883/1000000)⟩, ⟨15,9,false,(4313/5000)⟩, ⟨16,8,true,(264153/1000000)⟩, ⟨17,9,false,(211911/250000)⟩, ⟨18,8,true,(63727/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125391/1000000),(2317/5000)), ((124121/1000000),(443701/1000000)), ((531167/1000000),(865753/1000000)), ((599927/1000000),(77067/100000)), ((277251/500000),(800973/1000000)), ((2683/5000),(77067/100000)), ((145969/500000),(602241/1000000)), ((125391/1000000),(338149/1000000)), ((63727/200000),(33753/62500)), ((695983/1000000),(211911/250000)), ((366149/500000),1), ((21631/125000),(352927/1000000)), ((124121/1000000),(290901/1000000)), ((56047/62500),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(410359/1000000)⟩, ⟨20,9,true,(324889/500000)⟩, ⟨21,8,false,(69389/125000)⟩, ⟨22,7,false,(338149/1000000)⟩, ⟨23,6,false,(602241/1000000)⟩, ⟨24,8,false,(33753/62500)⟩, ⟨24,9,true,(695983/1000000)⟩, ⟨25,3,false,(77067/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125391/1000000),(225487/500000)), ((144123/1000000),(443701/1000000)), ((606059/1000000),(26387/31250)), ((599927/1000000),(77067/100000)), ((599927/1000000),(800973/1000000)), ((599927/1000000),(77067/100000)), ((145969/500000),(602241/1000000)), ((125391/1000000),(338149/1000000)), ((63727/200000),(33753/62500)), ((695983/1000000),(211911/250000)), ((366149/500000),1), ((21631/125000),(352927/1000000)), ((144123/1000000),(290901/1000000)), ((56047/62500),1)]
def cutGroup4 : List Cut := [⟨25,5,true,(599927/1000000)⟩, ⟨26,2,true,(277251/500000)⟩, ⟨27,2,false,(26387/31250)⟩, ⟨28,0,false,(225487/500000)⟩, ⟨28,12,true,(144123/1000000)⟩, ⟨29,1,true,(144123/1000000)⟩, ⟨30,4,true,(599927/1000000)⟩, ⟨31,2,true,(606059/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((118807/500000),(350583/1000000)), ((34893/200000),(443701/1000000)), ((606059/1000000),(26387/31250)), ((599927/1000000),(77067/100000)), ((599927/1000000),(800973/1000000)), ((599927/1000000),(77067/100000)), ((145969/500000),(602241/1000000)), ((125391/1000000),(338149/1000000)), ((63727/200000),(33753/62500)), ((695983/1000000),(211911/250000)), ((845361/1000000),1), ((62833/250000),(352927/1000000)), ((144123/1000000),(290901/1000000)), ((56047/62500),1)]
def cutGroup5 : List Cut := [⟨32,0,true,(8821/50000)⟩, ⟨33,0,false,(49771/125000)⟩, ⟨34,0,true,(118807/500000)⟩, ⟨34,10,true,(185411/250000)⟩, ⟨35,1,true,(34893/200000)⟩, ⟨36,10,true,(845361/1000000)⟩, ⟨36,11,true,(62833/250000)⟩, ⟨37,0,false,(350583/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((118807/500000),(65563/200000)), ((34893/200000),(443701/1000000)), ((166359/250000),(26387/31250)), ((620509/1000000),(77067/100000)), ((166359/250000),(800973/1000000)), ((680469/1000000),(77067/100000)), ((145969/500000),(602241/1000000)), ((125391/1000000),(338149/1000000)), ((63727/200000),(33753/62500)), ((695983/1000000),(211911/250000)), ((845361/1000000),1), ((62833/250000),(352927/1000000)), ((34893/200000),(290901/1000000)), ((56047/62500),1)]
def cutGroup6 : List Cut := [⟨37,2,true,(166359/250000)⟩, ⟨37,5,true,(657701/1000000)⟩, ⟨1,3,true,(620509/1000000)⟩, ⟨2,4,true,(30051/50000)⟩, ⟨38,0,false,(65563/200000)⟩, ⟨38,4,true,(166359/250000)⟩, ⟨38,5,true,(680469/1000000)⟩, ⟨39,12,true,(34893/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨40,1,false,(25813/62500)⟩, ⟨5,1,false,(206113/1000000)⟩, ⟨5,3,false,(644971/1000000)⟩, ⟨5,4,false,(85599/125000)⟩, ⟨6,12,false,(239071/1000000)⟩, ⟨6,13,true,(951439/1000000)⟩, ⟨41,2,false,(763743/1000000)⟩, ⟨41,10,true,(940001/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state109, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmppmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state109, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  exact coordinate_false p hbox hs hstate109


end Stage0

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmppmppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmm
