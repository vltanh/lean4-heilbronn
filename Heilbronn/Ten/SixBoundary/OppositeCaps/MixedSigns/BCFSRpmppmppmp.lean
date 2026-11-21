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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmppm

/-! The scalar contradiction of the BC/FS route Rpmppmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmppmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78435635303/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-44280226991/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((109836342481/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-18961776531/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-34811901229/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48022404939/550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-27032646097/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-23758046193/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5916994727/687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-71380694019/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((38268762987/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨359, false, (735201/1000000)⟩, ⟨358, false, (455091/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨134, false, (432991223719/500000000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨37, false, (78350389173/125000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (2795526897/25000000000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (104967899343/500000000000)⟩, ⟨134, true, (112187636377/250000000000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5853193191/15625000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (34433335589/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2776102797/15625000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (735201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((735201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (455091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((455091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (429847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((429847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12758126761/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12758126761/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (432991223719/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((432991223719/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (455091/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((455091/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (575039972289/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((575039972289/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (735201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((735201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12648003009/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12648003009/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875507/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (435895877863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((435895877863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (142810588647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((142810588647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (80275861989/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((80275861989/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (735201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((735201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (316023944247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((316023944247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (80275861989/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((80275861989/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (20069126583/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((20069126583/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (46689/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((46689/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (278600107163/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((278600107163/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (78350389173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((78350389173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20069126583/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20069126583/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (429847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((429847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (400724876181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((400724876181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (10800239547/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((10800239547/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (318312997729/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((318312997729/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (354942351231/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-354942351231/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (2795526897/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-2795526897/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (67008776281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-67008776281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (544909/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-544909/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (104967899343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-104967899343/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (112187636377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-112187636377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (70153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-70153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5853193191/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5853193191/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (34433335589/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-34433335589/125000000000))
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
    floor_seed hs (0,3,5) true (544909/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-544909/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2776102797/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2776102797/15625000000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by simpa [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 53, 39], ⟨245, true, (297821/1000000)⟩⟩, ⟨.polynomial 1, [83, 52, 81, 56, 11], ⟨29, true, (25949/250000)⟩⟩, ⟨.polynomial 2, [61, 55, 60, 56, 13], ⟨126, true, (144029/1000000)⟩⟩, ⟨.polynomial 3, [79, 48, 75, 51, 26], ⟨358, true, (56037/500000)⟩⟩, ⟨.polynomial 4, [80, 47, 78, 48, 25], ⟨356, true, (78909/500000)⟩⟩, ⟨.polynomial 5, [80, 1, 77, 49, 27], ⟨138, true, (213213/1000000)⟩⟩, ⟨.polynomial 6, [63, 40, 61, 41, 16], ⟨479, true, (25949/250000)⟩⟩, ⟨.polynomial 7, [54, 44, 52, 47, 12], ⟨148, true, (119091/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (119091/1000000)⟩, ⟨479, true, (25949/250000)⟩, ⟨138, true, (213213/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨358, true, (56037/500000)⟩, ⟨126, true, (144029/1000000)⟩, ⟨29, true, (25949/250000)⟩, ⟨245, true, (297821/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 42, 74, 67, 26], ⟨129, true, (12247/125000)⟩⟩, ⟨.polynomial 9, [84, 39, 75, 53, 26], ⟨139, true, (119311/1000000)⟩⟩, ⟨.polynomial 10, [82, 47, 79, 55, 11], ⟨48, true, (113307/1000000)⟩⟩, ⟨.polynomial 11, [66, 41, 2, 47, 18], ⟨149, true, (100181/1000000)⟩⟩, ⟨.polynomial 12, [39, 88, 53, 83, 2, 82, 28], ⟨137, true, (13659/100000)⟩⟩, ⟨.polynomial 13, [12, 77, 49, 91, 68, 83, 20], ⟨47, true, (5489/40000)⟩⟩, ⟨.polynomial 14, [13, 80, 54, 12, 73, 82, 22], ⟨49, true, (290601/1000000)⟩⟩, ⟨.polynomial 15, [90, 68, 58, 96, 89, 69, 29], ⟨16, true, (1643/15625)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (1643/15625)⟩, ⟨49, true, (290601/1000000)⟩, ⟨47, true, (5489/40000)⟩, ⟨137, true, (13659/100000)⟩, ⟨149, true, (100181/1000000)⟩, ⟨48, true, (113307/1000000)⟩, ⟨139, true, (119311/1000000)⟩, ⟨129, true, (12247/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 96, 81, 75, 5, 13, 22], ⟨46, true, (21403/200000)⟩⟩, ⟨.polynomial 17, [16, 60, 70, 64, 75, 61, 30], ⟨456, true, (187023/1000000)⟩⟩, ⟨.polynomial 18, [76, 5, 68, 65, 75, 61, 31], ⟨467, true, (125167/1000000)⟩⟩, ⟨.polynomial 19, [72, 13, 68, 63, 71, 62, 32], ⟨568, true, (37547/250000)⟩⟩, ⟨.polynomial 20, [79, 61, 55, 80, 77, 10, 23], ⟨127, true, (15159/100000)⟩⟩, ⟨.polynomial 21, [97, 56, 91, 68, 94, 61, 39], ⟨357, true, (173757/1000000)⟩⟩, ⟨.polynomial 22, [84, 10, 63, 81, 82, 57, 26], ⟨279, true, (2137/15625)⟩⟩, ⟨.polynomial 23, [105, 55, 82, 93, 103, 61, 41], ⟨257, true, (13271/100000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (13271/100000)⟩, ⟨279, true, (2137/15625)⟩, ⟨357, true, (173757/1000000)⟩, ⟨127, true, (15159/100000)⟩, ⟨568, true, (37547/250000)⟩, ⟨467, true, (125167/1000000)⟩, ⟨456, true, (187023/1000000)⟩, ⟨46, true, (21403/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 89, 9, 73, 22, 57, 49], ⟨689, true, (31799/200000)⟩⟩, ⟨.polynomial 25, [101, 52, 96, 66, 100, 53, 27], ⟨79, true, (11931/100000)⟩⟩, ⟨.polynomial 26, [105, 9, 84], ⟨24, true, (58603/200000)⟩⟩, ⟨.polynomial 27, [101, 11, 70], ⟨13, true, (18197/62500)⟩⟩, ⟨.polynomial 28, [14, 95, 63], ⟨14, true, (12929/40000)⟩⟩, ⟨.polynomial 29, [99, 3, 57], ⟨59, true, (30531/100000)⟩⟩, ⟨.polynomial 30, [88, 83, 12], ⟨245, true, (373023/1000000)⟩⟩, ⟨.polynomial 31, [7, 10, 63], ⟨125, true, (3773/10000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (3773/10000)⟩, ⟨245, true, (373023/1000000)⟩, ⟨59, true, (30531/100000)⟩, ⟨14, true, (12929/40000)⟩, ⟨13, true, (18197/62500)⟩, ⟨24, true, (58603/200000)⟩, ⟨79, true, (11931/100000)⟩, ⟨689, true, (31799/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [85, 81, 12], ⟨258, true, (84047/250000)⟩⟩, ⟨.polynomial 33, [9, 10, 61], ⟨259, true, (181239/500000)⟩⟩, ⟨.polynomial 34, [15, 27, 60], ⟨469, true, (321963/1000000)⟩⟩, ⟨.polynomial 35, [7, 55], ⟨17, true, (2819/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 94, 19, 115, 108, 97, 81], ⟨368, true, (120171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 80, 21, 111, 26, 82, 29], ⟨468, true, (49859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 81, 22, 112, 107, 34, 69], ⟨568, true, (156887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 2, 104, 113, 110, 83, 70], ⟨156, true, (155251/500000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (155251/500000)⟩, ⟨568, true, (156887/1000000)⟩, ⟨468, true, (49859/500000)⟩, ⟨368, true, (120171/1000000)⟩, ⟨17, true, (2819/25000)⟩, ⟨469, true, (321963/1000000)⟩, ⟨259, true, (181239/500000)⟩, ⟨258, true, (84047/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨156, true, (155251/500000)⟩, ⟨568, true, (156887/1000000)⟩, ⟨468, true, (49859/500000)⟩, ⟨368, true, (120171/1000000)⟩, ⟨17, true, (2819/25000)⟩, ⟨469, true, (321963/1000000)⟩, ⟨259, true, (181239/500000)⟩, ⟨258, true, (84047/250000)⟩, ⟨125, true, (3773/10000)⟩, ⟨245, true, (373023/1000000)⟩, ⟨59, true, (30531/100000)⟩, ⟨14, true, (12929/40000)⟩, ⟨13, true, (18197/62500)⟩, ⟨24, true, (58603/200000)⟩, ⟨79, true, (11931/100000)⟩, ⟨689, true, (31799/200000)⟩, ⟨257, true, (13271/100000)⟩, ⟨279, true, (2137/15625)⟩, ⟨357, true, (173757/1000000)⟩, ⟨127, true, (15159/100000)⟩, ⟨456, true, (187023/1000000)⟩, ⟨46, true, (21403/200000)⟩, ⟨47, true, (5489/40000)⟩, ⟨149, true, (100181/1000000)⟩, ⟨139, true, (119311/1000000)⟩, ⟨129, true, (12247/125000)⟩, ⟨148, true, (119091/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨358, true, (56037/500000)⟩, ⟨126, true, (144029/1000000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨358, false, (455091/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (104967899343/500000000000)⟩, ⟨134, true, (112187636377/250000000000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (34433335589/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 28, 30, 31, 32, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 93, 95, 96, 98, 99, 101, 103, 105, 106, 109, 110, 111, 113, 114, 116, 117, 118, 119, 120, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [48, 3, 79, 85, 82, 18, 55], ⟨567, true, (53239/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 60, 5, 23, 11, 61, 57], ⟨579, true, (119431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 60, 6, 84, 91, 74, 31], ⟨267, true, (100389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [48, 1, 17, 85, 16, 12, 76], ⟨247, true, (182973/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 2, 18, 86, 25, 24, 9], ⟨467, true, (76503/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [50, 3, 19, 87, 84, 6, 20], ⟨678, true, (4577/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [49, 33, 78, 84, 94, 90, 88], ⟨67, true, (7283/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [49, 72, 36, 85, 14, 35, 64], ⟨568, true, (2071/12500)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (2071/12500)⟩, ⟨67, true, (7283/62500)⟩, ⟨678, true, (4577/40000)⟩, ⟨467, true, (76503/500000)⟩, ⟨247, true, (182973/500000)⟩, ⟨267, true, (100389/1000000)⟩, ⟨579, true, (119431/1000000)⟩, ⟨567, true, (53239/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 73, 37, 86, 25, 71, 62], ⟨679, true, (49669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [50, 73, 6, 87, 34, 33, 63], ⟨169, true, (98433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 30, 82, 85, 100, 21, 93], ⟨16, true, (149099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 31, 83, 86, 87, 19], ⟨126, true, (18049/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [52, 32, 84, 87, 51, 74], ⟨146, false, (154681/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [53, 33, 85, 88, 51, 73], ⟨469, false, (313483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [53, 73, 33, 10, 23, 76], ⟨457, true, (6003/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 74, 34, 11, 88, 38], ⟨479, true, (58043/500000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (58043/500000)⟩, ⟨457, true, (6003/62500)⟩, ⟨469, false, (313483/500000)⟩, ⟨146, false, (154681/250000)⟩, ⟨126, true, (18049/125000)⟩, ⟨16, true, (149099/1000000)⟩, ⟨169, true, (98433/1000000)⟩, ⟨679, true, (49669/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 75, 35, 12, 22, 76, 72], ⟨579, true, (121747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 0, 80, 35, 29, 100, 97], ⟨17, true, (149341/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 1, 81, 36, 83, 18, 8], ⟨167, true, (121797/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 0, 14, 78, 32, 109, 108], ⟨27, true, (132373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 11, 4, 15, 96, 8, 45], ⟨127, true, (40201/200000)⟩⟩, ⟨.polynomial 36, [18, 2], ⟨124, true, (182259/250000)⟩⟩, ⟨.polynomial 37, [19, 13], ⟨249, true, (706577/1000000)⟩⟩, ⟨.polynomial 38, [108, 12, 88], ⟨13, true, (335099/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (335099/1000000)⟩, ⟨249, true, (706577/1000000)⟩, ⟨124, true, (182259/250000)⟩, ⟨127, true, (40201/200000)⟩, ⟨27, true, (132373/1000000)⟩, ⟨167, true, (121797/1000000)⟩, ⟨17, true, (149341/1000000)⟩, ⟨579, true, (121747/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [109, 17, 88], ⟨37, true, (4727/15625)⟩⟩, ⟨.polynomial 40, [110, 104, 28], ⟨38, true, (306171/1000000)⟩⟩, ⟨.polynomial 41, [48, 8, 85], ⟨14, true, (189783/500000)⟩⟩, ⟨.polynomial 42, [109, 9, 85], ⟨15, true, (335341/1000000)⟩⟩, ⟨.polynomial 43, [106, 16, 93], ⟨123, true, (41299/125000)⟩⟩, ⟨.polynomial 44, [107, 26, 93], ⟨237, true, (286389/1000000)⟩⟩, ⟨.polynomial 45, [69, 9, 89], ⟨247, false, (577787/1000000)⟩⟩, ⟨.polynomial 46, [47, 10, 89], ⟨125, true, (85343/200000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (85343/200000)⟩, ⟨247, false, (577787/1000000)⟩, ⟨237, true, (286389/1000000)⟩, ⟨123, true, (41299/125000)⟩, ⟨15, true, (335341/1000000)⟩, ⟨14, true, (189783/500000)⟩, ⟨38, true, (306171/1000000)⟩, ⟨37, true, (4727/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨125, true, (85343/200000)⟩, ⟨247, false, (577787/1000000)⟩, ⟨237, true, (286389/1000000)⟩, ⟨123, true, (41299/125000)⟩, ⟨15, true, (335341/1000000)⟩, ⟨14, true, (189783/500000)⟩, ⟨38, true, (306171/1000000)⟩, ⟨37, true, (4727/15625)⟩, ⟨13, true, (335099/1000000)⟩, ⟨249, true, (706577/1000000)⟩, ⟨124, true, (182259/250000)⟩, ⟨127, true, (40201/200000)⟩, ⟨27, true, (132373/1000000)⟩, ⟨167, true, (121797/1000000)⟩, ⟨17, true, (149341/1000000)⟩, ⟨579, true, (121747/1000000)⟩, ⟨457, true, (6003/62500)⟩, ⟨469, false, (313483/500000)⟩, ⟨146, false, (154681/250000)⟩, ⟨16, true, (149099/1000000)⟩, ⟨679, true, (49669/500000)⟩, ⟨568, true, (2071/12500)⟩, ⟨678, true, (4577/40000)⟩, ⟨467, true, (76503/500000)⟩, ⟨247, true, (182973/500000)⟩, ⟨267, true, (100389/1000000)⟩, ⟨567, true, (53239/500000)⟩, ⟨468, true, (49859/500000)⟩, ⟨368, true, (120171/1000000)⟩, ⟨245, true, (373023/1000000)⟩, ⟨24, true, (58603/200000)⟩, ⟨257, true, (13271/100000)⟩, ⟨279, true, (2137/15625)⟩, ⟨149, true, (100181/1000000)⟩, ⟨148, true, (119091/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨358, false, (455091/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (104967899343/500000000000)⟩, ⟨134, true, (112187636377/250000000000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (34433335589/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 31, 34, 35, 41, 45, 48, 49, 55, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 117, 118, 119, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [77, 76, 21], ⟨258, true, (1099/3125)⟩⟩, ⟨.polynomial 48, [32, 33, 16], ⟨259, true, (15649/40000)⟩⟩, ⟨.polynomial 49, [27, 78, 24], ⟨278, true, (153907/500000)⟩⟩, ⟨.polynomial 50, [67, 26, 16], ⟨146, true, (367803/1000000)⟩⟩, ⟨.polynomial 51, [30, 19, 24], ⟨569, true, (327563/1000000)⟩⟩, ⟨.polynomial 52, [35, 5, 95, 34, 50], ⟨25, true, (91607/500000)⟩⟩, ⟨.polynomial 53, [9, 84, 86, 16, 47], ⟨234, true, (23559/200000)⟩⟩, ⟨.polynomial 54, [86, 5, 16, 84, 53], ⟨269, true, (36991/250000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (36991/250000)⟩, ⟨234, true, (23559/200000)⟩, ⟨25, true, (91607/500000)⟩, ⟨569, true, (327563/1000000)⟩, ⟨146, true, (367803/1000000)⟩, ⟨278, true, (153907/500000)⟩, ⟨259, true, (15649/40000)⟩, ⟨258, true, (1099/3125)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [18, 33, 87, 19, 9], ⟨126, true, (159021/1000000)⟩⟩, ⟨.polynomial 3, [96, 81, 15, 84, 66], ⟨358, true, (11683/100000)⟩⟩, ⟨.polynomial 56, [3, 76, 39, 82, 50], ⟨248, true, (1003/10000)⟩⟩, ⟨.polynomial 6, [35, 44, 20, 75, 56], ⟨479, true, (117427/1000000)⟩⟩, ⟨.polynomial 8, [102, 45, 95, 22, 65], ⟨129, true, (1613/15625)⟩⟩, ⟨.polynomial 9, [21, 74, 96, 84, 65], ⟨139, true, (25487/200000)⟩⟩, ⟨.polynomial 10, [20, 80, 98, 86, 51], ⟨48, true, (5943/50000)⟩⟩, ⟨.polynomial 11, [24, 76, 2, 80, 57], ⟨149, true, (102437/1000000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (102437/1000000)⟩, ⟨48, true, (5943/50000)⟩, ⟨139, true, (25487/200000)⟩, ⟨129, true, (1613/15625)⟩, ⟨479, true, (117427/1000000)⟩, ⟨248, true, (1003/10000)⟩, ⟨358, true, (11683/100000)⟩, ⟨126, true, (159021/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [76, 103, 84, 20, 2, 101, 67], ⟨137, true, (72963/500000)⟩⟩, ⟨.polynomial 57, [46, 31, 84, 29, 27, 102, 60], ⟨47, true, (87247/500000)⟩⟩, ⟨.polynomial 16, [45, 108, 100, 28, 3, 9, 59], ⟨46, true, (22949/200000)⟩⟩, ⟨.polynomial 17, [48, 89, 96, 93, 98, 90, 67], ⟨456, true, (197913/1000000)⟩⟩, ⟨.polynomial 58, [30, 48, 54, 101, 9, 90, 61], ⟨346, true, (8071/62500)⟩⟩, ⟨.polynomial 59, [15, 85, 106, 31, 33, 88, 74], ⟨257, true, (137317/1000000)⟩⟩, ⟨.polynomial 21, [109, 86, 107, 96, 29, 89, 75], ⟨357, true, (88989/500000)⟩⟩, ⟨.polynomial 60, [1, 57, 20, 90, 22, 87, 68], ⟨578, true, (103593/1000000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (103593/1000000)⟩, ⟨357, true, (88989/500000)⟩, ⟨257, true, (137317/1000000)⟩, ⟨346, true, (8071/62500)⟩, ⟨456, true, (197913/1000000)⟩, ⟨46, true, (22949/200000)⟩, ⟨47, true, (87247/500000)⟩, ⟨137, true, (72963/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [49, 8, 44, 34, 16, 88, 42], ⟨279, true, (155909/1000000)⟩⟩, ⟨.polynomial 23, [55, 88, 35, 110, 115, 41, 78], ⟨257, true, (34799/250000)⟩⟩, ⟨.polynomial 62, [55, 86, 91, 37, 24, 90, 70], ⟨157, true, (102533/1000000)⟩⟩, ⟨.polynomial 63, [37, 109, 32, 103, 117, 54, 86], ⟨168, true, (88257/500000)⟩⟩, ⟨.polynomial 25, [115, 88, 32, 96, 36, 43, 66], ⟨79, true, (142679/1000000)⟩⟩, ⟨.polynomial 26, [118, 10, 108], ⟨24, true, (60149/200000)⟩⟩, ⟨.polynomial 64, [116, 11, 9], ⟨34, true, (336881/1000000)⟩⟩, ⟨.polynomial 28, [13, 45, 95], ⟨14, true, (83367/200000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (83367/200000)⟩, ⟨34, true, (336881/1000000)⟩, ⟨24, true, (60149/200000)⟩, ⟨79, true, (142679/1000000)⟩, ⟨168, true, (88257/500000)⟩, ⟨157, true, (102533/1000000)⟩, ⟨257, true, (34799/250000)⟩, ⟨279, true, (155909/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [117, 46, 5], ⟨15, true, (172437/500000)⟩⟩, ⟨.polynomial 29, [118, 4, 48], ⟨59, true, (178713/500000)⟩⟩, ⟨.polynomial 30, [113, 111, 14], ⟨245, true, (383913/1000000)⟩⟩, ⟨.polynomial 33, [9, 10, 50], ⟨259, true, (104213/250000)⟩⟩, ⟨.polynomial 66, [27, 112, 8], ⟨128, true, (85707/200000)⟩⟩, ⟨.polynomial 67, [110, 105, 25], ⟨349, true, (210181/500000)⟩⟩, ⟨.polynomial 34, [61, 26, 58], ⟨469, true, (369771/1000000)⟩⟩, ⟨.polynomial 68, [41, 40], ⟨234, true, (124637/1000000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (124637/1000000)⟩, ⟨469, true, (369771/1000000)⟩, ⟨349, true, (210181/500000)⟩, ⟨128, true, (85707/200000)⟩, ⟨259, true, (104213/250000)⟩, ⟨245, true, (383913/1000000)⟩, ⟨59, true, (178713/500000)⟩, ⟨15, true, (172437/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨234, true, (124637/1000000)⟩, ⟨469, true, (369771/1000000)⟩, ⟨349, true, (210181/500000)⟩, ⟨128, true, (85707/200000)⟩, ⟨259, true, (104213/250000)⟩, ⟨245, true, (383913/1000000)⟩, ⟨59, true, (178713/500000)⟩, ⟨15, true, (172437/500000)⟩, ⟨14, true, (83367/200000)⟩, ⟨34, true, (336881/1000000)⟩, ⟨24, true, (60149/200000)⟩, ⟨79, true, (142679/1000000)⟩, ⟨157, true, (102533/1000000)⟩, ⟨257, true, (34799/250000)⟩, ⟨279, true, (155909/1000000)⟩, ⟨578, true, (103593/1000000)⟩, ⟨357, true, (88989/500000)⟩, ⟨456, true, (197913/1000000)⟩, ⟨46, true, (22949/200000)⟩, ⟨47, true, (87247/500000)⟩, ⟨137, true, (72963/500000)⟩, ⟨149, true, (102437/1000000)⟩, ⟨48, true, (5943/50000)⟩, ⟨139, true, (25487/200000)⟩, ⟨129, true, (1613/15625)⟩, ⟨358, true, (11683/100000)⟩, ⟨126, true, (159021/1000000)⟩, ⟨569, true, (327563/1000000)⟩, ⟨146, true, (367803/1000000)⟩, ⟨258, true, (1099/3125)⟩, ⟨247, false, (577787/1000000)⟩, ⟨38, true, (306171/1000000)⟩, ⟨37, true, (4727/15625)⟩, ⟨249, true, (706577/1000000)⟩, ⟨124, true, (182259/250000)⟩, ⟨127, true, (40201/200000)⟩, ⟨27, true, (132373/1000000)⟩, ⟨17, true, (149341/1000000)⟩, ⟨469, false, (313483/500000)⟩, ⟨16, true, (149099/1000000)⟩, ⟨148, true, (119091/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨358, false, (455091/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (34433335589/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 35, 36, 39, 41, 46, 47, 49, 50, 51, 52, 54, 57, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [7], ⟨13, true, (172437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 82, 19, 92, 32, 83, 78], ⟨368, true, (6207/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 77, 41, 90, 24, 79, 42], ⟨468, true, (100523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [63, 1, 87, 91, 90, 19, 18], ⟨567, true, (108951/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 73, 41, 23, 10, 74, 71], ⟨579, true, (125919/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 17, 42, 92, 15, 10, 39], ⟨247, true, (191053/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 18, 43, 93, 97, 86, 32], ⟨267, true, (641/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [65, 19, 44, 94, 97, 36, 10], ⟨278, true, (63511/200000)⟩⟩]
def state14 : List Endpoint := [⟨278, true, (63511/200000)⟩, ⟨267, true, (641/6250)⟩, ⟨247, true, (191053/500000)⟩, ⟨579, true, (125919/1000000)⟩, ⟨567, true, (108951/1000000)⟩, ⟨468, true, (100523/1000000)⟩, ⟨368, true, (6207/50000)⟩, ⟨13, true, (172437/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 20, 45, 95, 26, 25, 36], ⟨467, true, (17073/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [66, 4, 20, 96, 18, 87, 11], ⟨347, true, (54851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [65, 51, 90, 93, 46, 42, 97], ⟨67, true, (31989/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [65, 86, 37, 94, 40, 36, 79], ⟨568, true, (85651/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 87, 38, 95, 26, 85, 78], ⟨679, true, (10211/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [66, 87, 6, 96, 37, 36, 79], ⟨169, true, (6303/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 31, 94, 95, 106, 22, 21], ⟨16, true, (34119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 32, 95, 96, 48, 19], ⟨269, true, (75709/500000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (75709/500000)⟩, ⟨16, true, (34119/200000)⟩, ⟨169, true, (6303/62500)⟩, ⟨679, true, (10211/100000)⟩, ⟨568, true, (85651/500000)⟩, ⟨67, true, (31989/250000)⟩, ⟨347, true, (54851/250000)⟩, ⟨467, true, (17073/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 85, 51, 10, 67], ⟨127, false, (198343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [68, 86, 52, 11, 22, 89], ⟨457, true, (49847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 87, 53, 12, 51, 39], ⟨479, true, (120273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 88, 54, 13, 23, 89, 86], ⟨579, true, (127547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [50, 11, 13, 101, 54, 55], ⟨126, true, (1011/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 22, 5, 102, 72, 42], ⟨146, false, (61753/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 3, 95, 12, 97, 50, 8], ⟨167, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [65, 3, 96, 39, 22, 30, 108], ⟨17, true, (168557/1000000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (168557/1000000)⟩, ⟨167, true, (15801/125000)⟩, ⟨146, false, (61753/100000)⟩, ⟨126, true, (1011/6250)⟩, ⟨579, true, (127547/1000000)⟩, ⟨479, true, (120273/1000000)⟩, ⟨457, true, (49847/500000)⟩, ⟨127, false, (198343/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨17, true, (168557/1000000)⟩, ⟨167, true, (15801/125000)⟩, ⟨146, false, (61753/100000)⟩, ⟨126, true, (1011/6250)⟩, ⟨479, true, (120273/1000000)⟩, ⟨457, true, (49847/500000)⟩, ⟨127, false, (198343/500000)⟩, ⟨16, true, (34119/200000)⟩, ⟨679, true, (10211/100000)⟩, ⟨568, true, (85651/500000)⟩, ⟨67, true, (31989/250000)⟩, ⟨347, true, (54851/250000)⟩, ⟨467, true, (17073/100000)⟩, ⟨278, true, (63511/200000)⟩, ⟨267, true, (641/6250)⟩, ⟨247, true, (191053/500000)⟩, ⟨567, true, (108951/1000000)⟩, ⟨468, true, (100523/1000000)⟩, ⟨368, true, (6207/50000)⟩, ⟨234, true, (124637/1000000)⟩, ⟨245, true, (383913/1000000)⟩, ⟨24, true, (60149/200000)⟩, ⟨157, true, (102533/1000000)⟩, ⟨257, true, (34799/250000)⟩, ⟨279, true, (155909/1000000)⟩, ⟨47, true, (87247/500000)⟩, ⟨137, true, (72963/500000)⟩, ⟨149, true, (102437/1000000)⟩, ⟨129, true, (1613/15625)⟩, ⟨569, true, (327563/1000000)⟩, ⟨124, true, (182259/250000)⟩, ⟨469, false, (313483/500000)⟩, ⟨356, true, (78909/500000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨358, false, (455091/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (34433335589/125000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 29, 34, 36, 37, 38, 43, 44, 45, 48, 51, 58, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 1, 12, 60, 21, 83, 82], ⟨27, true, (5421/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 2, 13, 61, 62, 59, 30], ⟨579, true, (5133/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 10, 6, 14, 32, 5, 30], ⟨127, true, (10819/50000)⟩⟩, ⟨.polynomial 36, [17, 4], ⟨124, true, (367909/500000)⟩⟩, ⟨.polynomial 37, [18, 12], ⟨249, true, (4447/6250)⟩⟩, ⟨.polynomial 38, [84, 12, 71], ⟨13, true, (71319/200000)⟩⟩, ⟨.polynomial 39, [85, 16, 71], ⟨37, true, (78489/250000)⟩⟩, ⟨.polynomial 40, [86, 82, 25], ⟨38, true, (15507/50000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (15507/50000)⟩, ⟨37, true, (78489/250000)⟩, ⟨13, true, (71319/200000)⟩, ⟨249, true, (4447/6250)⟩, ⟨124, true, (367909/500000)⟩, ⟨127, true, (10819/50000)⟩, ⟨579, true, (5133/40000)⟩, ⟨27, true, (5421/40000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [33, 8, 68], ⟨14, true, (436051/1000000)⟩⟩, ⟨.polynomial 42, [87, 9, 31], ⟨15, true, (36409/100000)⟩⟩, ⟨.polynomial 44, [84, 24, 75], ⟨237, true, (3607/12500)⟩⟩, ⟨.polynomial 70, [53, 83, 14], ⟨146, false, (77129/125000)⟩⟩, ⟨.polynomial 45, [54, 9, 72], ⟨247, false, (140603/250000)⟩⟩, ⟨.polynomial 46, [36, 10, 35], ⟨125, true, (458109/1000000)⟩⟩, ⟨.polynomial 47, [85, 84, 23], ⟨258, true, (178651/500000)⟩⟩, ⟨.polynomial 48, [38, 39, 13], ⟨259, true, (42343/100000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (42343/100000)⟩, ⟨258, true, (178651/500000)⟩, ⟨125, true, (458109/1000000)⟩, ⟨247, false, (140603/250000)⟩, ⟨146, false, (77129/125000)⟩, ⟨237, true, (3607/12500)⟩, ⟨15, true, (36409/100000)⟩, ⟨14, true, (436051/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [27, 42, 76], ⟨134, true, (45833/100000)⟩⟩, ⟨.polynomial 50, [77, 29, 18], ⟨146, true, (195069/500000)⟩⟩, ⟨.polynomial 51, [34, 16, 26], ⟨569, true, (169693/500000)⟩⟩, ⟨.polynomial 52, [40, 5, 102, 39, 61], ⟨25, true, (19899/100000)⟩⟩, ⟨.polynomial 55, [16, 34, 92, 17, 7], ⟨126, true, (84981/500000)⟩⟩, ⟨.polynomial 72, [93, 45, 16, 35, 8], ⟨269, true, (155531/1000000)⟩⟩, ⟨.polynomial 3, [102, 90, 14, 91, 76], ⟨358, true, (4701/40000)⟩⟩, ⟨.polynomial 56, [42, 85, 43, 91, 60], ⟨248, true, (25981/250000)⟩⟩]
def state19 : List Endpoint := [⟨248, true, (25981/250000)⟩, ⟨358, true, (4701/40000)⟩, ⟨269, true, (155531/1000000)⟩, ⟨126, true, (84981/500000)⟩, ⟨25, true, (19899/100000)⟩, ⟨569, true, (169693/500000)⟩, ⟨146, true, (195069/500000)⟩, ⟨134, true, (45833/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [7, 86, 92, 87, 61], ⟨148, true, (121049/1000000)⟩⟩, ⟨.polynomial 8, [108, 52, 101, 21, 75], ⟨129, true, (104357/1000000)⟩⟩, ⟨.polynomial 9, [20, 84, 102, 93, 75], ⟨139, true, (32637/250000)⟩⟩, ⟨.polynomial 73, [42, 84, 51, 87, 33], ⟨479, true, (126133/1000000)⟩⟩, ⟨.polynomial 10, [20, 90, 105, 96, 62], ⟨48, true, (119671/1000000)⟩⟩, ⟨.polynomial 11, [24, 87, 3, 90, 68], ⟨149, true, (20641/200000)⟩⟩, ⟨.polynomial 12, [87, 110, 94, 20, 3, 108, 78], ⟨137, true, (7527/50000)⟩⟩, ⟨.polynomial 57, [51, 31, 94, 30, 27, 109, 71], ⟨47, true, (93459/500000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (93459/500000)⟩, ⟨137, true, (7527/50000)⟩, ⟨149, true, (20641/200000)⟩, ⟨48, true, (119671/1000000)⟩, ⟨479, true, (126133/1000000)⟩, ⟨139, true, (32637/250000)⟩, ⟨129, true, (104357/1000000)⟩, ⟨148, true, (121049/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [49, 115, 107, 28, 3, 11, 70], ⟨46, true, (29327/250000)⟩⟩, ⟨.polynomial 17, [53, 99, 104, 16, 105, 100, 78], ⟨456, true, (200877/1000000)⟩⟩, ⟨.polynomial 58, [30, 52, 9, 108, 10, 100, 72], ⟨346, true, (67111/500000)⟩⟩, ⟨.polynomial 59, [15, 95, 113, 31, 34, 98, 85], ⟨257, true, (140691/1000000)⟩⟩, ⟨.polynomial 21, [116, 96, 114, 19, 29, 99, 86], ⟨357, true, (181221/1000000)⟩⟩, ⟨.polynomial 60, [1, 12, 50, 100, 22, 97, 79], ⟨578, true, (106467/1000000)⟩⟩, ⟨.polynomial 61, [52, 8, 46, 34, 16, 98, 26], ⟨279, true, (162363/1000000)⟩⟩, ⟨.polynomial 23, [60, 61, 35, 117, 122, 44, 89], ⟨257, true, (29059/200000)⟩⟩]
def state21 : List Endpoint := [⟨257, true, (29059/200000)⟩, ⟨279, true, (162363/1000000)⟩, ⟨578, true, (106467/1000000)⟩, ⟨357, true, (181221/1000000)⟩, ⟨257, true, (140691/1000000)⟩, ⟨346, true, (67111/500000)⟩, ⟨456, true, (200877/1000000)⟩, ⟨46, true, (29327/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨257, true, (29059/200000)⟩, ⟨279, true, (162363/1000000)⟩, ⟨578, true, (106467/1000000)⟩, ⟨357, true, (181221/1000000)⟩, ⟨346, true, (67111/500000)⟩, ⟨456, true, (200877/1000000)⟩, ⟨46, true, (29327/250000)⟩, ⟨47, true, (93459/500000)⟩, ⟨137, true, (7527/50000)⟩, ⟨149, true, (20641/200000)⟩, ⟨48, true, (119671/1000000)⟩, ⟨479, true, (126133/1000000)⟩, ⟨139, true, (32637/250000)⟩, ⟨129, true, (104357/1000000)⟩, ⟨148, true, (121049/1000000)⟩, ⟨358, true, (4701/40000)⟩, ⟨126, true, (84981/500000)⟩, ⟨569, true, (169693/500000)⟩, ⟨146, true, (195069/500000)⟩, ⟨259, true, (42343/100000)⟩, ⟨258, true, (178651/500000)⟩, ⟨247, false, (140603/250000)⟩, ⟨237, true, (3607/12500)⟩, ⟨15, true, (36409/100000)⟩, ⟨14, true, (436051/1000000)⟩, ⟨38, true, (15507/50000)⟩, ⟨37, true, (78489/250000)⟩, ⟨13, true, (71319/200000)⟩, ⟨124, true, (367909/500000)⟩, ⟨127, true, (10819/50000)⟩, ⟨579, true, (5133/40000)⟩, ⟨27, true, (5421/40000)⟩, ⟨17, true, (168557/1000000)⟩, ⟨16, true, (34119/200000)⟩, ⟨347, true, (54851/250000)⟩, ⟨247, true, (191053/500000)⟩, ⟨468, true, (100523/1000000)⟩, ⟨245, true, (383913/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (142810588647/250000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 47, 51, 55, 57, 60, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [37, 62, 66, 29, 19, 65, 46], ⟨157, true, (13593/125000)⟩⟩, ⟨.polynomial 63, [29, 81, 25, 76, 88, 37, 62], ⟨168, true, (92937/500000)⟩⟩, ⟨.polynomial 25, [86, 64, 25, 71, 29, 32, 42], ⟨79, true, (75781/500000)⟩⟩, ⟨.polynomial 26, [89, 9, 80], ⟨24, true, (75827/250000)⟩⟩, ⟨.polynomial 64, [87, 10, 8], ⟨34, true, (34453/100000)⟩⟩, ⟨.polynomial 28, [12, 37, 70], ⟨14, true, (17939/40000)⟩⟩, ⟨.polynomial 65, [88, 38, 5], ⟨15, true, (370301/1000000)⟩⟩, ⟨.polynomial 30, [84, 83, 12], ⟨245, true, (386877/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (386877/1000000)⟩, ⟨15, true, (370301/1000000)⟩, ⟨14, true, (17939/40000)⟩, ⟨34, true, (34453/100000)⟩, ⟨24, true, (75827/250000)⟩, ⟨79, true, (75781/500000)⟩, ⟨168, true, (92937/500000)⟩, ⟨157, true, (13593/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [55, 85, 24], ⟨146, false, (60883/100000)⟩⟩, ⟨.polynomial 75, [44, 55, 10], ⟨479, false, (165519/500000)⟩⟩, ⟨.polynomial 33, [10, 11, 40], ⟨259, true, (435983/1000000)⟩⟩, ⟨.polynomial 66, [27, 86, 9], ⟨128, true, (112209/250000)⟩⟩, ⟨.polynomial 67, [46, 81, 23], ⟨349, true, (438537/1000000)⟩⟩, ⟨.polynomial 68, [35, 34], ⟨234, true, (129919/1000000)⟩⟩, ⟨.polynomial 69, [7], ⟨13, true, (370301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 92, 21, 101, 40, 93, 88], ⟨368, true, (1559/12500)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (1559/12500)⟩, ⟨13, true, (370301/1000000)⟩, ⟨234, true, (129919/1000000)⟩, ⟨349, true, (438537/1000000)⟩, ⟨128, true, (112209/250000)⟩, ⟨259, true, (435983/1000000)⟩, ⟨479, false, (165519/500000)⟩, ⟨146, false, (60883/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 87, 49, 99, 26, 89, 30], ⟨468, true, (25231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [73, 1, 97, 100, 99, 20, 19], ⟨567, true, (27493/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 17, 50, 100, 14, 10, 46], ⟨247, true, (193937/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 18, 51, 101, 105, 95, 35], ⟨267, true, (20829/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [74, 19, 52, 102, 105, 40, 8], ⟨278, true, (64829/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 20, 53, 103, 27, 26, 39], ⟨467, true, (143/800)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [75, 52, 19, 104, 17, 96, 9], ⟨347, true, (224301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [74, 61, 99, 102, 54, 49, 105], ⟨67, true, (65039/500000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (65039/500000)⟩, ⟨347, true, (224301/1000000)⟩, ⟨467, true, (143/800)⟩, ⟨278, true, (64829/200000)⟩, ⟨267, true, (20829/200000)⟩, ⟨247, true, (193937/500000)⟩, ⟨567, true, (27493/250000)⟩, ⟨468, true, (25231/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 95, 40, 103, 44, 39, 88], ⟨568, true, (17261/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 96, 41, 104, 26, 94, 87], ⟨679, true, (25761/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [75, 96, 6, 105, 39, 38, 88], ⟨169, true, (50847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 32, 103, 104, 114, 21, 20], ⟨16, true, (178287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [75, 93, 57, 9, 80, 78], ⟨237, false, (571177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [76, 94, 58, 10, 76], ⟨127, false, (195459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [77, 95, 59, 11, 22, 98], ⟨457, true, (100897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 96, 60, 12, 20, 97, 94], ⟨579, true, (32397/250000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (32397/250000)⟩, ⟨457, true, (100897/1000000)⟩, ⟨127, false, (195459/500000)⟩, ⟨237, false, (571177/1000000)⟩, ⟨16, true, (178287/1000000)⟩, ⟨169, true, (50847/500000)⟩, ⟨679, true, (25761/250000)⟩, ⟨568, true, (17261/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨579, true, (32397/250000)⟩, ⟨457, true, (100897/1000000)⟩, ⟨127, false, (195459/500000)⟩, ⟨237, false, (571177/1000000)⟩, ⟨16, true, (178287/1000000)⟩, ⟨169, true, (50847/500000)⟩, ⟨679, true, (25761/250000)⟩, ⟨568, true, (17261/100000)⟩, ⟨67, true, (65039/500000)⟩, ⟨347, true, (224301/1000000)⟩, ⟨467, true, (143/800)⟩, ⟨278, true, (64829/200000)⟩, ⟨267, true, (20829/200000)⟩, ⟨247, true, (193937/500000)⟩, ⟨567, true, (27493/250000)⟩, ⟨468, true, (25231/250000)⟩, ⟨368, true, (1559/12500)⟩, ⟨13, true, (370301/1000000)⟩, ⟨234, true, (129919/1000000)⟩, ⟨479, false, (165519/500000)⟩, ⟨146, false, (60883/100000)⟩, ⟨245, true, (386877/1000000)⟩, ⟨15, true, (370301/1000000)⟩, ⟨34, true, (34453/100000)⟩, ⟨24, true, (75827/250000)⟩, ⟨157, true, (13593/125000)⟩, ⟨257, true, (29059/200000)⟩, ⟨279, true, (162363/1000000)⟩, ⟨357, true, (181221/1000000)⟩, ⟨47, true, (93459/500000)⟩, ⟨137, true, (7527/50000)⟩, ⟨149, true, (20641/200000)⟩, ⟨479, true, (126133/1000000)⟩, ⟨129, true, (104357/1000000)⟩, ⟨569, true, (169693/500000)⟩, ⟨146, true, (195069/500000)⟩, ⟨247, false, (140603/250000)⟩, ⟨124, true, (367909/500000)⟩, ⟨127, true, (10819/50000)⟩, ⟨356, true, (78909/500000)⟩, ⟨359, false, (735201/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 27, 28, 31, 32, 33, 35, 39, 40, 41, 43, 45, 49, 50, 53, 60, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [36, 10, 12, 77, 37, 38], ⟨126, true, (34407/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [37, 11, 13, 78, 48, 20], ⟨469, false, (77919/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 34, 71, 11, 73, 37, 7], ⟨167, true, (129231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 3, 72, 31, 20, 25, 84], ⟨17, true, (35391/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [24, 1, 14, 69, 28, 91, 90], ⟨27, true, (3441/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 2, 15, 70, 71, 68, 39], ⟨579, true, (26127/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 12, 38, 16, 43, 5, 39], ⟨127, true, (44487/200000)⟩⟩, ⟨.polynomial 36, [19, 4], ⟨124, true, (370113/500000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (370113/500000)⟩, ⟨127, true, (44487/200000)⟩, ⟨579, true, (26127/200000)⟩, ⟨27, true, (3441/25000)⟩, ⟨17, true, (35391/200000)⟩, ⟨167, true, (129231/1000000)⟩, ⟨469, false, (77919/125000)⟩, ⟨126, true, (34407/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [20, 14], ⟨249, true, (714039/1000000)⟩⟩, ⟨.polynomial 39, [92, 17, 79], ⟨37, true, (158039/500000)⟩⟩, ⟨.polynomial 40, [93, 90, 26], ⟨38, true, (971/3125)⟩⟩, ⟨.polynomial 41, [40, 7, 76], ⟨14, true, (456873/1000000)⟩⟩, ⟨.polynomial 42, [94, 8, 37], ⟨15, true, (378699/1000000)⟩⟩, ⟨.polynomial 44, [92, 25, 83], ⟨237, true, (58029/200000)⟩⟩, ⟨.polynomial 70, [62, 91, 13], ⟨146, false, (606757/1000000)⟩⟩, ⟨.polynomial 45, [63, 8, 80], ⟨247, false, (556357/1000000)⟩⟩]
def state27 : List Endpoint := [⟨247, false, (556357/1000000)⟩, ⟨146, false, (606757/1000000)⟩, ⟨237, true, (58029/200000)⟩, ⟨15, true, (378699/1000000)⟩, ⟨14, true, (456873/1000000)⟩, ⟨38, true, (971/3125)⟩, ⟨37, true, (158039/500000)⟩, ⟨249, true, (714039/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [92, 91, 23], ⟨258, true, (35861/100000)⟩⟩, ⟨.polynomial 48, [43, 44, 11], ⟨259, true, (438293/1000000)⟩⟩, ⟨.polynomial 71, [27, 48, 83], ⟨134, true, (467841/1000000)⟩⟩, ⟨.polynomial 50, [84, 29, 16], ⟨146, true, (400981/1000000)⟩⟩, ⟨.polynomial 51, [34, 14, 26], ⟨569, true, (343651/1000000)⟩⟩, ⟨.polynomial 55, [13, 33, 98, 14, 5], ⟨126, true, (35149/200000)⟩⟩, ⟨.polynomial 72, [99, 49, 13, 34, 6], ⟨269, true, (80401/500000)⟩⟩, ⟨.polynomial 3, [107, 96, 12, 97, 82], ⟨358, true, (117627/1000000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (117627/1000000)⟩, ⟨269, true, (80401/500000)⟩, ⟨126, true, (35149/200000)⟩, ⟨569, true, (343651/1000000)⟩, ⟨146, true, (400981/1000000)⟩, ⟨134, true, (467841/1000000)⟩, ⟨259, true, (438293/1000000)⟩, ⟨258, true, (35861/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [48, 92, 12, 45, 72], ⟨45, true, (124687/500000)⟩⟩, ⟨.polynomial 77, [48, 92, 0, 98, 68], ⟨48, true, (121367/1000000)⟩⟩, ⟨.polynomial 56, [44, 93, 47, 99, 69], ⟨248, true, (105609/1000000)⟩⟩, ⟨.polynomial 7, [8, 94, 100, 95, 70], ⟨148, true, (7687/62500)⟩⟩, ⟨.polynomial 8, [115, 59, 109, 20, 83], ⟨129, true, (52501/500000)⟩⟩, ⟨.polynomial 9, [46, 92, 110, 101, 83], ⟨139, true, (132533/1000000)⟩⟩, ⟨.polynomial 73, [43, 92, 57, 95, 32], ⟨479, true, (65451/500000)⟩⟩, ⟨.polynomial 11, [22, 94, 2, 97, 76], ⟨149, true, (20721/200000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (20721/200000)⟩, ⟨479, true, (65451/500000)⟩, ⟨139, true, (132533/1000000)⟩, ⟨129, true, (52501/500000)⟩, ⟨148, true, (7687/62500)⟩, ⟨248, true, (105609/1000000)⟩, ⟨48, true, (121367/1000000)⟩, ⟨45, true, (124687/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [94, 116, 101, 19, 2, 114, 85], ⟨137, true, (152943/1000000)⟩⟩, ⟨.polynomial 57, [54, 29, 101, 28, 25, 115, 79], ⟨47, true, (38481/200000)⟩⟩, ⟨.polynomial 16, [49, 121, 114, 26, 8, 12, 78], ⟨46, true, (59513/500000)⟩⟩, ⟨.polynomial 17, [56, 106, 111, 16, 112, 107, 85], ⟨456, true, (50671/250000)⟩⟩, ⟨.polynomial 58, [28, 52, 8, 115, 9, 107, 80], ⟨346, true, (135793/1000000)⟩⟩, ⟨.polynomial 21, [121, 102, 119, 18, 27, 105, 92], ⟨357, true, (91393/500000)⟩⟩, ⟨.polynomial 60, [64, 10, 49, 106, 21, 103, 86], ⟨578, true, (108583/1000000)⟩⟩, ⟨.polynomial 61, [51, 7, 45, 31, 16, 104, 24], ⟨279, true, (8407/50000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (8407/50000)⟩, ⟨578, true, (108583/1000000)⟩, ⟨357, true, (91393/500000)⟩, ⟨346, true, (135793/1000000)⟩, ⟨456, true, (50671/250000)⟩, ⟨46, true, (59513/500000)⟩, ⟨47, true, (38481/200000)⟩, ⟨137, true, (152943/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨279, true, (8407/50000)⟩, ⟨578, true, (108583/1000000)⟩, ⟨357, true, (91393/500000)⟩, ⟨346, true, (135793/1000000)⟩, ⟨456, true, (50671/250000)⟩, ⟨46, true, (59513/500000)⟩, ⟨47, true, (38481/200000)⟩, ⟨137, true, (152943/1000000)⟩, ⟨149, true, (20721/200000)⟩, ⟨479, true, (65451/500000)⟩, ⟨139, true, (132533/1000000)⟩, ⟨129, true, (52501/500000)⟩, ⟨148, true, (7687/62500)⟩, ⟨48, true, (121367/1000000)⟩, ⟨358, true, (117627/1000000)⟩, ⟨126, true, (35149/200000)⟩, ⟨569, true, (343651/1000000)⟩, ⟨146, true, (400981/1000000)⟩, ⟨259, true, (438293/1000000)⟩, ⟨258, true, (35861/100000)⟩, ⟨247, false, (556357/1000000)⟩, ⟨237, true, (58029/200000)⟩, ⟨15, true, (378699/1000000)⟩, ⟨38, true, (971/3125)⟩, ⟨37, true, (158039/500000)⟩, ⟨124, true, (370113/500000)⟩, ⟨127, true, (44487/200000)⟩, ⟨579, true, (26127/200000)⟩, ⟨27, true, (3441/25000)⟩, ⟨17, true, (35391/200000)⟩, ⟨457, true, (100897/1000000)⟩, ⟨237, false, (571177/1000000)⟩, ⟨16, true, (178287/1000000)⟩, ⟨347, true, (224301/1000000)⟩, ⟨247, true, (193937/500000)⟩, ⟨13, true, (370301/1000000)⟩, ⟨245, true, (386877/1000000)⟩, ⟨24, true, (75827/250000)⟩, ⟨157, true, (13593/125000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨234, false, (316023944247/500000000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 41, 43, 44, 49, 53, 57, 61, 64, 65, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [37, 38, 25, 81, 86, 30, 54], ⟨257, true, (148867/1000000)⟩⟩, ⟨.polynomial 78, [73, 33, 14, 71, 24, 18, 59], ⟨168, true, (190231/1000000)⟩⟩, ⟨.polynomial 62, [38, 63, 67, 28, 20, 66, 48], ⟨157, true, (1391/12500)⟩⟩, ⟨.polynomial 25, [86, 64, 25, 71, 38, 30, 43], ⟨79, true, (156183/1000000)⟩⟩, ⟨.polynomial 26, [89, 9, 80], ⟨24, true, (152513/500000)⟩⟩, ⟨.polynomial 64, [87, 10, 8], ⟨34, true, (347819/1000000)⟩⟩, ⟨.polynomial 28, [12, 35, 70], ⟨14, true, (11559/25000)⟩⟩, ⟨.polynomial 65, [88, 36, 4], ⟨15, true, (76247/200000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (76247/200000)⟩, ⟨14, true, (11559/25000)⟩, ⟨34, true, (347819/1000000)⟩, ⟨24, true, (152513/500000)⟩, ⟨79, true, (156183/1000000)⟩, ⟨157, true, (1391/12500)⟩, ⟨168, true, (190231/1000000)⟩, ⟨257, true, (148867/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [84, 83, 12], ⟨245, true, (97171/250000)⟩⟩, ⟨.polynomial 74, [56, 85, 24], ⟨146, false, (603047/1000000)⟩⟩, ⟨.polynomial 75, [44, 56, 10], ⟨479, false, (319493/1000000)⟩⟩, ⟨.polynomial 66, [26, 85, 9], ⟨128, true, (14343/31250)⟩⟩, ⟨.polynomial 67, [45, 80, 21], ⟨349, true, (448203/1000000)⟩⟩, ⟨.polynomial 68, [34, 33], ⟨234, true, (2647/20000)⟩⟩, ⟨.polynomial 69, [6], ⟨13, true, (76247/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 91, 20, 100, 38, 92, 87], ⟨368, true, (24961/200000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (24961/200000)⟩, ⟨13, true, (76247/200000)⟩, ⟨234, true, (2647/20000)⟩, ⟨349, true, (448203/1000000)⟩, ⟨128, true, (14343/31250)⟩, ⟨479, false, (319493/1000000)⟩, ⟨146, false, (603047/1000000)⟩, ⟨245, true, (97171/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 86, 48, 98, 29, 88, 28], ⟨468, true, (101451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [72, 1, 96, 99, 98, 19, 18], ⟨567, true, (55293/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 15, 47, 99, 13, 9, 43], ⟨247, true, (391099/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 16, 48, 100, 104, 94, 34], ⟨267, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [73, 17, 49, 101, 104, 39, 8], ⟨278, true, (163499/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 18, 50, 102, 26, 25, 38], ⟨467, true, (182907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [74, 49, 18, 103, 16, 95, 9], ⟨347, true, (7097/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 62, 98, 101, 51, 47, 104], ⟨67, true, (327/2500)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (327/2500)⟩, ⟨347, true, (7097/31250)⟩, ⟨467, true, (182907/1000000)⟩, ⟨278, true, (163499/500000)⟩, ⟨267, true, (52491/500000)⟩, ⟨247, true, (391099/1000000)⟩, ⟨567, true, (55293/500000)⟩, ⟨468, true, (101451/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 94, 39, 102, 43, 38, 87], ⟨568, true, (21609/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 95, 40, 103, 25, 93, 86], ⟨679, true, (103881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [57, 95, 6, 104, 37, 36, 87], ⟨169, true, (5111/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 31, 102, 103, 113, 20, 19], ⟨16, true, (2838/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [75, 92, 54, 9, 87, 82], ⟨17, false, (92269/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [76, 93, 55, 10, 80, 78], ⟨237, false, (571107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 94, 56, 11, 77], ⟨127, false, (387693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [78, 95, 57, 12, 22, 98], ⟨457, true, (20317/200000)⟩⟩]
def state34 : List Endpoint := [⟨457, true, (20317/200000)⟩, ⟨127, false, (387693/1000000)⟩, ⟨237, false, (571107/1000000)⟩, ⟨17, false, (92269/250000)⟩, ⟨16, true, (2838/15625)⟩, ⟨169, true, (5111/50000)⟩, ⟨679, true, (103881/1000000)⟩, ⟨568, true, (21609/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨457, true, (20317/200000)⟩, ⟨127, false, (387693/1000000)⟩, ⟨237, false, (571107/1000000)⟩, ⟨17, false, (92269/250000)⟩, ⟨16, true, (2838/15625)⟩, ⟨169, true, (5111/50000)⟩, ⟨679, true, (103881/1000000)⟩, ⟨568, true, (21609/125000)⟩, ⟨67, true, (327/2500)⟩, ⟨347, true, (7097/31250)⟩, ⟨467, true, (182907/1000000)⟩, ⟨278, true, (163499/500000)⟩, ⟨267, true, (52491/500000)⟩, ⟨247, true, (391099/1000000)⟩, ⟨567, true, (55293/500000)⟩, ⟨468, true, (101451/1000000)⟩, ⟨368, true, (24961/200000)⟩, ⟨13, true, (76247/200000)⟩, ⟨234, true, (2647/20000)⟩, ⟨479, false, (319493/1000000)⟩, ⟨146, false, (603047/1000000)⟩, ⟨245, true, (97171/250000)⟩, ⟨14, true, (11559/25000)⟩, ⟨34, true, (347819/1000000)⟩, ⟨24, true, (152513/500000)⟩, ⟨157, true, (1391/12500)⟩, ⟨257, true, (148867/1000000)⟩, ⟨279, true, (8407/50000)⟩, ⟨47, true, (38481/200000)⟩, ⟨137, true, (152943/1000000)⟩, ⟨149, true, (20721/200000)⟩, ⟨479, true, (65451/500000)⟩, ⟨129, true, (52501/500000)⟩, ⟨569, true, (343651/1000000)⟩, ⟨146, true, (400981/1000000)⟩, ⟨247, false, (556357/1000000)⟩, ⟨124, true, (370113/500000)⟩, ⟨127, true, (44487/200000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 43, 48, 49, 52, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [35, 10, 12, 74, 36, 37], ⟨126, true, (176859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [36, 11, 13, 75, 46, 20], ⟨469, false, (617361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 33, 68, 11, 19, 24, 80], ⟨17, true, (90639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 34, 69, 12, 71, 37, 8], ⟨167, true, (65321/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [24, 0, 14, 66, 28, 88, 87], ⟨27, true, (34733/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 1, 15, 67, 68, 65, 38], ⟨579, true, (65827/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 12, 37, 16, 42, 5, 38], ⟨127, true, (56781/250000)⟩⟩, ⟨.polynomial 36, [19, 3], ⟨124, true, (371237/500000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (371237/500000)⟩, ⟨127, true, (56781/250000)⟩, ⟨579, true, (65827/500000)⟩, ⟨27, true, (34733/250000)⟩, ⟨167, true, (65321/500000)⟩, ⟨17, true, (90639/500000)⟩, ⟨469, false, (617361/1000000)⟩, ⟨126, true, (176859/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [20, 14], ⟨249, true, (715713/1000000)⟩⟩, ⟨.polynomial 39, [89, 17, 76], ⟨37, true, (198/625)⟩⟩, ⟨.polynomial 40, [90, 87, 26], ⟨38, true, (62161/200000)⟩⟩, ⟨.polynomial 41, [39, 8, 73], ⟨14, true, (466683/1000000)⟩⟩, ⟨.polynomial 42, [91, 9, 37], ⟨15, true, (192779/500000)⟩⟩, ⟨.polynomial 44, [89, 25, 80], ⟨237, true, (145491/500000)⟩⟩, ⟨.polynomial 70, [60, 88, 13], ⟨146, false, (601933/1000000)⟩⟩, ⟨.polynomial 45, [61, 8, 77], ⟨247, false, (137917/250000)⟩⟩]
def state36 : List Endpoint := [⟨247, false, (137917/250000)⟩, ⟨146, false, (601933/1000000)⟩, ⟨237, true, (145491/500000)⟩, ⟨15, true, (192779/500000)⟩, ⟨14, true, (466683/1000000)⟩, ⟨38, true, (62161/200000)⟩, ⟨37, true, (198/625)⟩, ⟨249, true, (715713/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [89, 88, 23], ⟨258, true, (44859/125000)⟩⟩, ⟨.polynomial 48, [43, 44, 11], ⟨259, true, (448661/1000000)⟩⟩, ⟨.polynomial 71, [27, 47, 80], ⟨134, true, (473047/1000000)⟩⟩, ⟨.polynomial 50, [81, 29, 15], ⟨146, true, (406549/1000000)⟩⟩, ⟨.polynomial 51, [34, 14, 26], ⟨569, true, (346121/1000000)⟩⟩, ⟨.polynomial 55, [13, 33, 95, 14, 5], ⟨126, true, (8979/50000)⟩⟩, ⟨.polynomial 72, [96, 49, 13, 34, 6], ⟨269, true, (2571/15625)⟩⟩, ⟨.polynomial 3, [104, 93, 12, 94, 79], ⟨358, true, (58821/500000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (58821/500000)⟩, ⟨269, true, (2571/15625)⟩, ⟨126, true, (8979/50000)⟩, ⟨569, true, (346121/1000000)⟩, ⟨146, true, (406549/1000000)⟩, ⟨134, true, (473047/1000000)⟩, ⟨259, true, (448661/1000000)⟩, ⟨258, true, (44859/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [48, 89, 12, 45, 70], ⟨45, true, (127479/500000)⟩⟩, ⟨.polynomial 77, [48, 89, 0, 95, 66], ⟨48, true, (6159/50000)⟩⟩, ⟨.polynomial 56, [44, 90, 47, 96, 67], ⟨248, true, (4259/40000)⟩⟩, ⟨.polynomial 7, [8, 91, 97, 92, 68], ⟨148, true, (15507/125000)⟩⟩, ⟨.polynomial 8, [112, 58, 106, 20, 80], ⟨129, true, (105331/1000000)⟩⟩, ⟨.polynomial 79, [46, 88, 107, 58, 32], ⟨139, true, (67301/500000)⟩⟩, ⟨.polynomial 73, [43, 89, 57, 92, 31], ⟨479, true, (2683/20000)⟩⟩, ⟨.polynomial 11, [22, 91, 2, 94, 74], ⟨149, true, (51929/500000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (51929/500000)⟩, ⟨479, true, (2683/20000)⟩, ⟨139, true, (67301/500000)⟩, ⟨129, true, (105331/1000000)⟩, ⟨148, true, (15507/125000)⟩, ⟨248, true, (4259/40000)⟩, ⟨48, true, (6159/50000)⟩, ⟨45, true, (127479/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [91, 113, 98, 19, 2, 111, 82], ⟨137, true, (30847/200000)⟩⟩, ⟨.polynomial 57, [54, 30, 98, 28, 25, 112, 77], ⟨47, true, (48837/250000)⟩⟩, ⟨.polynomial 16, [49, 118, 111, 26, 8, 12, 76], ⟨46, true, (120281/1000000)⟩⟩, ⟨.polynomial 17, [56, 103, 108, 16, 109, 104, 83], ⟨456, true, (203699/1000000)⟩⟩, ⟨.polynomial 58, [28, 52, 8, 112, 9, 104, 78], ⟨346, true, (136419/1000000)⟩⟩, ⟨.polynomial 21, [118, 99, 116, 18, 27, 102, 89], ⟨357, true, (183563/1000000)⟩⟩, ⟨.polynomial 60, [64, 10, 49, 103, 21, 100, 84], ⟨578, true, (21947/200000)⟩⟩, ⟨.polynomial 61, [51, 7, 45, 31, 16, 101, 24], ⟨279, true, (171671/1000000)⟩⟩]
def state39 : List Endpoint := [⟨279, true, (171671/1000000)⟩, ⟨578, true, (21947/200000)⟩, ⟨357, true, (183563/1000000)⟩, ⟨346, true, (136419/1000000)⟩, ⟨456, true, (203699/1000000)⟩, ⟨46, true, (120281/1000000)⟩, ⟨47, true, (48837/250000)⟩, ⟨137, true, (30847/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨279, true, (171671/1000000)⟩, ⟨578, true, (21947/200000)⟩, ⟨357, true, (183563/1000000)⟩, ⟨346, true, (136419/1000000)⟩, ⟨456, true, (203699/1000000)⟩, ⟨46, true, (120281/1000000)⟩, ⟨47, true, (48837/250000)⟩, ⟨137, true, (30847/200000)⟩, ⟨149, true, (51929/500000)⟩, ⟨479, true, (2683/20000)⟩, ⟨139, true, (67301/500000)⟩, ⟨129, true, (105331/1000000)⟩, ⟨148, true, (15507/125000)⟩, ⟨48, true, (6159/50000)⟩, ⟨358, true, (58821/500000)⟩, ⟨126, true, (8979/50000)⟩, ⟨569, true, (346121/1000000)⟩, ⟨146, true, (406549/1000000)⟩, ⟨259, true, (448661/1000000)⟩, ⟨258, true, (44859/125000)⟩, ⟨247, false, (137917/250000)⟩, ⟨237, true, (145491/500000)⟩, ⟨15, true, (192779/500000)⟩, ⟨38, true, (62161/200000)⟩, ⟨37, true, (198/625)⟩, ⟨124, true, (371237/500000)⟩, ⟨127, true, (56781/250000)⟩, ⟨579, true, (65827/500000)⟩, ⟨27, true, (34733/250000)⟩, ⟨17, true, (90639/500000)⟩, ⟨457, true, (20317/200000)⟩, ⟨237, false, (571107/1000000)⟩, ⟨16, true, (2838/15625)⟩, ⟨347, true, (7097/31250)⟩, ⟨247, true, (391099/1000000)⟩, ⟨13, true, (76247/200000)⟩, ⟨245, true, (97171/250000)⟩, ⟨24, true, (152513/500000)⟩, ⟨157, true, (1391/12500)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 40, 42, 44, 49, 53, 57, 61, 64, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [37, 38, 25, 80, 85, 30, 53], ⟨257, true, (75259/500000)⟩⟩, ⟨.polynomial 78, [72, 33, 14, 70, 24, 18, 58], ⟨168, true, (193031/1000000)⟩⟩, ⟨.polynomial 62, [38, 62, 66, 28, 20, 65, 48], ⟨157, true, (7067/62500)⟩⟩, ⟨.polynomial 25, [85, 63, 25, 70, 38, 30, 43], ⟨79, true, (79519/500000)⟩⟩, ⟨.polynomial 26, [88, 9, 79], ⟨24, true, (306281/1000000)⟩⟩, ⟨.polynomial 64, [86, 10, 8], ⟨34, true, (3497/10000)⟩⟩, ⟨.polynomial 28, [12, 35, 69], ⟨14, true, (234813/500000)⟩⟩, ⟨.polynomial 80, [13, 3, 16], ⟨49, true, (61067/125000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (61067/125000)⟩, ⟨14, true, (234813/500000)⟩, ⟨34, true, (3497/10000)⟩, ⟨24, true, (306281/1000000)⟩, ⟨79, true, (79519/500000)⟩, ⟨157, true, (7067/62500)⟩, ⟨168, true, (193031/1000000)⟩, ⟨257, true, (75259/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 65, [88, 37, 5], ⟨15, true, (7747/20000)⟩⟩, ⟨.polynomial 30, [84, 83, 13], ⟨245, true, (389699/1000000)⟩⟩, ⟨.polynomial 74, [57, 85, 25], ⟨146, false, (149803/250000)⟩⟩, ⟨.polynomial 75, [45, 57, 11], ⟨479, false, (312737/1000000)⟩⟩, ⟨.polynomial 66, [27, 85, 10], ⟨128, true, (465611/1000000)⟩⟩, ⟨.polynomial 67, [46, 80, 22], ⟨349, true, (227127/500000)⟩⟩, ⟨.polynomial 68, [35, 34], ⟨234, true, (26813/200000)⟩⟩, ⟨.polynomial 69, [6], ⟨13, true, (7747/20000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (7747/20000)⟩, ⟨234, true, (26813/200000)⟩, ⟨349, true, (227127/500000)⟩, ⟨128, true, (465611/1000000)⟩, ⟨479, false, (312737/1000000)⟩, ⟨146, false, (149803/250000)⟩, ⟨245, true, (389699/1000000)⟩, ⟨15, true, (7747/20000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 91, 21, 100, 39, 92, 87], ⟨368, true, (124817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 86, 49, 98, 30, 88, 29], ⟨468, true, (101867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [72, 1, 96, 99, 98, 20, 19], ⟨567, true, (27727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 16, 48, 99, 14, 9, 44], ⟨247, true, (392993/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 17, 49, 100, 104, 94, 35], ⟨267, true, (105537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [73, 18, 50, 101, 104, 40, 8], ⟨278, true, (328569/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 19, 51, 102, 27, 26, 39], ⟨467, true, (92641/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [74, 50, 19, 103, 17, 95, 9], ⟨347, true, (28587/125000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (28587/125000)⟩, ⟨467, true, (92641/500000)⟩, ⟨278, true, (328569/1000000)⟩, ⟨267, true, (105537/1000000)⟩, ⟨247, true, (392993/1000000)⟩, ⟨567, true, (27727/250000)⟩, ⟨468, true, (101867/1000000)⟩, ⟨368, true, (124817/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [74, 63, 98, 101, 52, 48, 104], ⟨67, true, (131169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 94, 40, 102, 44, 39, 87], ⟨568, true, (172921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 95, 41, 103, 26, 93, 86], ⟨679, true, (13049/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [58, 95, 6, 104, 38, 37, 87], ⟨169, true, (20539/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 32, 102, 103, 113, 21, 19], ⟨16, true, (36687/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [76, 92, 55, 9, 87, 82], ⟨17, false, (367453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 93, 56, 10, 77], ⟨127, false, (385799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [78, 94, 57, 11, 21, 97], ⟨457, true, (20397/200000)⟩⟩]
def state43 : List Endpoint := [⟨457, true, (20397/200000)⟩, ⟨127, false, (385799/1000000)⟩, ⟨17, false, (367453/1000000)⟩, ⟨16, true, (36687/200000)⟩, ⟨169, true, (20539/200000)⟩, ⟨679, true, (13049/125000)⟩, ⟨568, true, (172921/1000000)⟩, ⟨67, true, (131169/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨457, true, (20397/200000)⟩, ⟨127, false, (385799/1000000)⟩, ⟨17, false, (367453/1000000)⟩, ⟨16, true, (36687/200000)⟩, ⟨169, true, (20539/200000)⟩, ⟨679, true, (13049/125000)⟩, ⟨568, true, (172921/1000000)⟩, ⟨67, true, (131169/1000000)⟩, ⟨347, true, (28587/125000)⟩, ⟨467, true, (92641/500000)⟩, ⟨278, true, (328569/1000000)⟩, ⟨267, true, (105537/1000000)⟩, ⟨247, true, (392993/1000000)⟩, ⟨567, true, (27727/250000)⟩, ⟨468, true, (101867/1000000)⟩, ⟨368, true, (124817/1000000)⟩, ⟨13, true, (7747/20000)⟩, ⟨234, true, (26813/200000)⟩, ⟨479, false, (312737/1000000)⟩, ⟨146, false, (149803/250000)⟩, ⟨245, true, (389699/1000000)⟩, ⟨49, true, (61067/125000)⟩, ⟨14, true, (234813/500000)⟩, ⟨34, true, (3497/10000)⟩, ⟨24, true, (306281/1000000)⟩, ⟨157, true, (7067/62500)⟩, ⟨257, true, (75259/500000)⟩, ⟨279, true, (171671/1000000)⟩, ⟨47, true, (48837/250000)⟩, ⟨137, true, (30847/200000)⟩, ⟨149, true, (51929/500000)⟩, ⟨479, true, (2683/20000)⟩, ⟨129, true, (105331/1000000)⟩, ⟨569, true, (346121/1000000)⟩, ⟨146, true, (406549/1000000)⟩, ⟨247, false, (137917/250000)⟩, ⟨124, true, (371237/500000)⟩, ⟨127, true, (56781/250000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (70153/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 38, 39, 40, 41, 43, 48, 49, 52, 57, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [35, 9, 11, 74, 36, 37], ⟨126, true, (180327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [36, 10, 12, 75, 46, 19], ⟨469, false, (613147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 33, 68, 10, 18, 24, 80], ⟨17, true, (184257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 34, 69, 11, 71, 37, 7], ⟨167, true, (32857/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 0, 13, 66, 28, 88, 87], ⟨27, true, (139779/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 1, 14, 67, 68, 65, 38], ⟨579, true, (26457/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 11, 37, 15, 42, 5, 38], ⟨127, true, (28777/125000)⟩⟩, ⟨.polynomial 36, [18, 3], ⟨124, true, (148763/200000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (148763/200000)⟩, ⟨127, true, (28777/125000)⟩, ⟨579, true, (26457/200000)⟩, ⟨27, true, (139779/1000000)⟩, ⟨167, true, (32857/250000)⟩, ⟨17, true, (184257/1000000)⟩, ⟨469, false, (613147/1000000)⟩, ⟨126, true, (180327/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [19, 13], ⟨249, true, (716779/1000000)⟩⟩, ⟨.polynomial 39, [89, 16, 76], ⟨37, true, (317169/1000000)⟩⟩, ⟨.polynomial 40, [90, 87, 25], ⟨38, true, (310817/1000000)⟩⟩, ⟨.polynomial 41, [39, 8, 73], ⟨14, true, (94521/200000)⟩⟩, ⟨.polynomial 42, [91, 9, 37], ⟨15, true, (390329/1000000)⟩⟩, ⟨.polynomial 44, [89, 24, 80], ⟨237, true, (291537/1000000)⟩⟩, ⟨.polynomial 70, [60, 88, 13], ⟨146, false, (119693/200000)⟩⟩, ⟨.polynomial 45, [61, 8, 77], ⟨247, false, (17143/31250)⟩⟩]
def state45 : List Endpoint := [⟨247, false, (17143/31250)⟩, ⟨146, false, (119693/200000)⟩, ⟨237, true, (291537/1000000)⟩, ⟨15, true, (390329/1000000)⟩, ⟨14, true, (94521/200000)⟩, ⟨38, true, (310817/1000000)⟩, ⟨37, true, (317169/1000000)⟩, ⟨249, true, (716779/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [89, 88, 22], ⟨258, true, (358921/1000000)⟩⟩, ⟨.polynomial 48, [43, 44, 11], ⟨259, true, (227237/500000)⟩⟩, ⟨.polynomial 71, [26, 47, 80], ⟨134, true, (475931/1000000)⟩⟩, ⟨.polynomial 50, [81, 28, 15], ⟨146, true, (40971/100000)⟩⟩, ⟨.polynomial 51, [33, 14, 25], ⟨569, true, (69517/200000)⟩⟩, ⟨.polynomial 1, [45, 53, 105, 12, 67], ⟨29, true, (28367/250000)⟩⟩, ⟨.polynomial 55, [14, 33, 96, 15, 6], ⟨126, true, (91063/500000)⟩⟩, ⟨.polynomial 72, [97, 50, 14, 34, 7], ⟨269, true, (166999/1000000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (166999/1000000)⟩, ⟨126, true, (91063/500000)⟩, ⟨29, true, (28367/250000)⟩, ⟨569, true, (69517/200000)⟩, ⟨146, true, (40971/100000)⟩, ⟨134, true, (475931/1000000)⟩, ⟨259, true, (227237/500000)⟩, ⟨258, true, (358921/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [105, 94, 13, 95, 80], ⟨358, true, (29411/250000)⟩⟩, ⟨.polynomial 76, [49, 90, 13, 45, 71], ⟨45, true, (129171/500000)⟩⟩, ⟨.polynomial 77, [49, 90, 0, 96, 67], ⟨48, true, (3883/31250)⟩⟩, ⟨.polynomial 56, [44, 91, 47, 97, 68], ⟨248, true, (107033/1000000)⟩⟩, ⟨.polynomial 81, [45, 90, 40, 9, 74], ⟨347, true, (45769/200000)⟩⟩, ⟨.polynomial 7, [10, 93, 99, 94, 70], ⟨148, true, (24929/200000)⟩⟩, ⟨.polynomial 8, [114, 60, 108, 22, 82], ⟨129, true, (10553/100000)⟩⟩, ⟨.polynomial 79, [47, 90, 109, 60, 33], ⟨139, true, (137071/1000000)⟩⟩]
def state47 : List Endpoint := [⟨139, true, (137071/1000000)⟩, ⟨129, true, (10553/100000)⟩, ⟨148, true, (24929/200000)⟩, ⟨347, true, (45769/200000)⟩, ⟨248, true, (107033/1000000)⟩, ⟨48, true, (3883/31250)⟩, ⟨45, true, (129171/500000)⟩, ⟨358, true, (29411/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [44, 91, 59, 94, 33], ⟨479, true, (34029/250000)⟩⟩, ⟨.polynomial 11, [24, 93, 2, 96, 76], ⟨149, true, (52009/500000)⟩⟩, ⟨.polynomial 12, [93, 115, 100, 21, 2, 113, 84], ⟨137, true, (38821/250000)⟩⟩, ⟨.polynomial 57, [55, 32, 100, 30, 27, 114, 79], ⟨47, true, (24663/125000)⟩⟩, ⟨.polynomial 16, [50, 120, 113, 28, 9, 13, 78], ⟨46, true, (24217/200000)⟩⟩, ⟨.polynomial 17, [57, 105, 110, 18, 111, 106, 85], ⟨456, true, (25533/125000)⟩⟩, ⟨.polynomial 58, [30, 53, 8, 114, 10, 106, 80], ⟨346, true, (136757/1000000)⟩⟩, ⟨.polynomial 21, [120, 101, 118, 20, 29, 104, 91], ⟨357, true, (183989/1000000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (183989/1000000)⟩, ⟨346, true, (136757/1000000)⟩, ⟨456, true, (25533/125000)⟩, ⟨46, true, (24217/200000)⟩, ⟨47, true, (24663/125000)⟩, ⟨137, true, (38821/250000)⟩, ⟨149, true, (52009/500000)⟩, ⟨479, true, (34029/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨357, true, (183989/1000000)⟩, ⟨346, true, (136757/1000000)⟩, ⟨456, true, (25533/125000)⟩, ⟨46, true, (24217/200000)⟩, ⟨47, true, (24663/125000)⟩, ⟨137, true, (38821/250000)⟩, ⟨149, true, (52009/500000)⟩, ⟨479, true, (34029/250000)⟩, ⟨139, true, (137071/1000000)⟩, ⟨129, true, (10553/100000)⟩, ⟨148, true, (24929/200000)⟩, ⟨347, true, (45769/200000)⟩, ⟨48, true, (3883/31250)⟩, ⟨358, true, (29411/250000)⟩, ⟨269, true, (166999/1000000)⟩, ⟨126, true, (91063/500000)⟩, ⟨29, true, (28367/250000)⟩, ⟨569, true, (69517/200000)⟩, ⟨146, true, (40971/100000)⟩, ⟨259, true, (227237/500000)⟩, ⟨258, true, (358921/1000000)⟩, ⟨247, false, (17143/31250)⟩, ⟨146, false, (119693/200000)⟩, ⟨237, true, (291537/1000000)⟩, ⟨15, true, (390329/1000000)⟩, ⟨38, true, (310817/1000000)⟩, ⟨37, true, (317169/1000000)⟩, ⟨124, true, (148763/200000)⟩, ⟨127, true, (28777/125000)⟩, ⟨579, true, (26457/200000)⟩, ⟨27, true, (139779/1000000)⟩, ⟨17, true, (184257/1000000)⟩, ⟨457, true, (20397/200000)⟩, ⟨16, true, (36687/200000)⟩, ⟨679, true, (13049/125000)⟩, ⟨278, true, (328569/1000000)⟩, ⟨267, true, (105537/1000000)⟩, ⟨247, true, (392993/1000000)⟩, ⟨13, true, (7747/20000)⟩, ⟨245, true, (389699/1000000)⟩, ⟨49, true, (61067/125000)⟩, ⟨24, true, (306281/1000000)⟩, ⟨157, true, (7067/62500)⟩, ⟨257, true, (75259/500000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨24, false, (318312997729/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 37, 40, 43, 45, 50, 51, 52, 56, 60, 61, 64, 65, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [43, 10, 35, 71, 20, 68, 52], ⟨578, true, (55159/500000)⟩⟩, ⟨.polynomial 61, [37, 7, 35, 28, 15, 69, 23], ⟨279, true, (4351/25000)⟩⟩, ⟨.polynomial 82, [43, 19, 42, 80, 18, 4, 53], ⟨56, true, (49991/250000)⟩⟩, ⟨.polynomial 23, [44, 45, 30, 87, 92, 35, 61], ⟨257, true, (18957/125000)⟩⟩, ⟨.polynomial 78, [80, 37, 16, 78, 29, 22, 66], ⟨168, true, (194597/1000000)⟩⟩, ⟨.polynomial 62, [44, 70, 74, 33, 24, 73, 56], ⟨157, true, (57063/500000)⟩⟩, ⟨.polynomial 25, [92, 71, 30, 78, 44, 35, 51], ⟨79, true, (6431/40000)⟩⟩, ⟨.polynomial 26, [95, 10, 86], ⟨24, true, (61417/200000)⟩⟩]
def state49 : List Endpoint := [⟨24, true, (61417/200000)⟩, ⟨79, true, (6431/40000)⟩, ⟨157, true, (57063/500000)⟩, ⟨168, true, (194597/1000000)⟩, ⟨257, true, (18957/125000)⟩, ⟨56, true, (49991/250000)⟩, ⟨279, true, (4351/25000)⟩, ⟨578, true, (55159/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [93, 11, 9], ⟨34, true, (175421/500000)⟩⟩, ⟨.polynomial 28, [13, 40, 77], ⟨14, true, (474561/1000000)⟩⟩, ⟨.polynomial 80, [14, 3, 17], ⟨49, true, (98839/200000)⟩⟩, ⟨.polynomial 65, [95, 42, 5], ⟨15, true, (391383/1000000)⟩⟩, ⟨.polynomial 30, [91, 90, 14], ⟨245, true, (48783/125000)⟩⟩, ⟨.polynomial 74, [65, 92, 28], ⟨146, false, (298333/500000)⟩⟩, ⟨.polynomial 75, [51, 65, 12], ⟨479, false, (154237/500000)⟩⟩, ⟨.polynomial 66, [30, 92, 10], ⟨128, true, (469723/1000000)⟩⟩]
def state50 : List Endpoint := [⟨128, true, (469723/1000000)⟩, ⟨479, false, (154237/500000)⟩, ⟨146, false, (298333/500000)⟩, ⟨245, true, (48783/125000)⟩, ⟨15, true, (391383/1000000)⟩, ⟨49, true, (98839/200000)⟩, ⟨14, true, (474561/1000000)⟩, ⟨34, true, (175421/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 83, [27, 21, 84], ⟨134, true, (477129/1000000)⟩⟩, ⟨.polynomial 68, [40, 38], ⟨234, true, (67601/500000)⟩⟩, ⟨.polynomial 69, [6], ⟨13, true, (391383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 98, 22, 107, 44, 99, 95], ⟨368, true, (124819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 64, 17, 105, 103, 28, 86], ⟨169, true, (413/4000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 95, 54, 106, 33, 97, 31], ⟨468, true, (25527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [81, 2, 104, 107, 106, 22, 21], ⟨567, true, (111077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 17, 54, 107, 15, 10, 50], ⟨247, true, (394193/1000000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (394193/1000000)⟩, ⟨567, true, (111077/1000000)⟩, ⟨468, true, (25527/250000)⟩, ⟨169, true, (413/4000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨13, true, (391383/1000000)⟩, ⟨234, true, (67601/500000)⟩, ⟨134, true, (477129/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨247, true, (394193/1000000)⟩, ⟨567, true, (111077/1000000)⟩, ⟨468, true, (25527/250000)⟩, ⟨169, true, (413/4000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨13, true, (391383/1000000)⟩, ⟨234, true, (67601/500000)⟩, ⟨134, true, (477129/1000000)⟩, ⟨128, true, (469723/1000000)⟩, ⟨479, false, (154237/500000)⟩, ⟨146, false, (298333/500000)⟩, ⟨245, true, (48783/125000)⟩, ⟨15, true, (391383/1000000)⟩, ⟨49, true, (98839/200000)⟩, ⟨14, true, (474561/1000000)⟩, ⟨34, true, (175421/500000)⟩, ⟨24, true, (61417/200000)⟩, ⟨157, true, (57063/500000)⟩, ⟨257, true, (18957/125000)⟩, ⟨279, true, (4351/25000)⟩, ⟨456, true, (25533/125000)⟩, ⟨46, true, (24217/200000)⟩, ⟨47, true, (24663/125000)⟩, ⟨137, true, (38821/250000)⟩, ⟨149, true, (52009/500000)⟩, ⟨479, true, (34029/250000)⟩, ⟨129, true, (10553/100000)⟩, ⟨358, true, (29411/250000)⟩, ⟨126, true, (91063/500000)⟩, ⟨569, true, (69517/200000)⟩, ⟨146, true, (40971/100000)⟩, ⟨258, true, (358921/1000000)⟩, ⟨247, false, (17143/31250)⟩, ⟨37, true, (317169/1000000)⟩, ⟨124, true, (148763/200000)⟩, ⟨127, true, (28777/125000)⟩, ⟨27, true, (139779/1000000)⟩, ⟨17, true, (184257/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 26, 27, 28, 29, 30, 31, 33, 37, 39, 41, 42, 44, 45, 50, 51, 52, 54, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 17, 37, 76, 80, 71, 28], ⟨267, true, (52953/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [52, 18, 38, 77, 80, 32, 9], ⟨278, true, (329549/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 19, 39, 78, 23, 22, 32], ⟨467, true, (93373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 41, 74, 76, 39, 36, 79], ⟨67, true, (65699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 71, 32, 77, 35, 31, 64], ⟨568, true, (172929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 72, 33, 78, 24, 70, 63], ⟨679, true, (20947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 26, 77, 78, 87, 20, 18], ⟨16, true, (46161/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [53, 68, 42, 7, 64, 59], ⟨17, false, (14657/40000)⟩⟩]
def state52 : List Endpoint := [⟨17, false, (14657/40000)⟩, ⟨16, true, (46161/250000)⟩, ⟨679, true, (20947/200000)⟩, ⟨568, true, (172929/1000000)⟩, ⟨67, true, (65699/500000)⟩, ⟨467, true, (93373/500000)⟩, ⟨278, true, (329549/1000000)⟩, ⟨267, true, (52953/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 69, 43, 8, 54], ⟨127, false, (384599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [55, 70, 44, 9, 15, 16], ⟨347, true, (230163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [42, 7, 9, 82, 44, 45], ⟨126, true, (91313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [43, 8, 10, 83, 56, 20], ⟨469, false, (152589/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [57, 37, 31, 12, 23, 74], ⟨457, true, (102547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 38, 78, 3, 18, 27, 88], ⟨17, true, (931/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 39, 79, 4, 81, 44, 17], ⟨167, true, (131961/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [25, 0, 12, 76, 31, 96, 95], ⟨27, true, (140347/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (140347/1000000)⟩, ⟨167, true, (131961/1000000)⟩, ⟨17, true, (931/5000)⟩, ⟨457, true, (102547/1000000)⟩, ⟨469, false, (152589/250000)⟩, ⟨126, true, (91313/500000)⟩, ⟨347, true, (230163/1000000)⟩, ⟨127, false, (384599/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 1, 13, 77, 78, 75, 45], ⟨579, true, (132681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 11, 42, 14, 51, 6, 43], ⟨127, true, (929/4000)⟩⟩, ⟨.polynomial 36, [17, 3], ⟨124, true, (744717/1000000)⟩⟩, ⟨.polynomial 37, [18, 13], ⟨249, true, (717491/1000000)⟩⟩, ⟨.polynomial 39, [97, 16, 86], ⟨37, true, (158699/500000)⟩⟩, ⟨.polynomial 40, [98, 95, 25], ⟨38, true, (310819/1000000)⟩⟩, ⟨.polynomial 41, [44, 8, 83], ⟨14, true, (59563/125000)⟩⟩, ⟨.polynomial 42, [99, 9, 40], ⟨15, true, (196663/500000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (196663/500000)⟩, ⟨14, true, (59563/125000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨37, true, (158699/500000)⟩, ⟨249, true, (717491/1000000)⟩, ⟨124, true, (744717/1000000)⟩, ⟨127, true, (929/4000)⟩, ⟨579, true, (132681/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [97, 23, 90], ⟨237, true, (145953/500000)⟩⟩, ⟨.polynomial 70, [71, 97, 14], ⟨146, false, (298083/500000)⟩⟩, ⟨.polynomial 45, [72, 8, 87], ⟨247, false, (273271/500000)⟩⟩, ⟨.polynomial 47, [98, 97, 22], ⟨258, true, (358929/1000000)⟩⟩, ⟨.polynomial 48, [46, 47, 11], ⟨259, true, (458377/1000000)⟩⟩, ⟨.polynomial 71, [19, 52, 90], ⟨134, true, (478447/1000000)⟩⟩, ⟨.polynomial 84, [20, 95, 55], ⟨349, true, (459279/1000000)⟩⟩, ⟨.polynomial 50, [92, 28, 16], ⟨146, true, (411707/1000000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (411707/1000000)⟩, ⟨349, true, (459279/1000000)⟩, ⟨134, true, (478447/1000000)⟩, ⟨259, true, (458377/1000000)⟩, ⟨258, true, (358929/1000000)⟩, ⟨247, false, (273271/500000)⟩, ⟨146, false, (298083/500000)⟩, ⟨237, true, (145953/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [33, 15, 26], ⟨569, true, (348493/1000000)⟩⟩, ⟨.polynomial 1, [49, 59, 114, 13, 79], ⟨29, true, (7107/62500)⟩⟩, ⟨.polynomial 55, [15, 33, 106, 16, 7], ⟨126, true, (183827/1000000)⟩⟩, ⟨.polynomial 72, [107, 54, 15, 34, 8], ⟨269, true, (84323/500000)⟩⟩, ⟨.polynomial 76, [52, 100, 13, 47, 82], ⟨45, true, (260517/1000000)⟩⟩, ⟨.polynomial 77, [52, 100, 0, 106, 78], ⟨48, true, (62467/500000)⟩⟩, ⟨.polynomial 56, [44, 101, 49, 107, 79], ⟨248, true, (107381/1000000)⟩⟩, ⟨.polynomial 81, [45, 100, 39, 9, 85], ⟨347, true, (230759/1000000)⟩⟩]
def state56 : List Endpoint := [⟨347, true, (230759/1000000)⟩, ⟨248, true, (107381/1000000)⟩, ⟨48, true, (62467/500000)⟩, ⟨45, true, (260517/1000000)⟩, ⟨269, true, (84323/500000)⟩, ⟨126, true, (183827/1000000)⟩, ⟨29, true, (7107/62500)⟩, ⟨569, true, (348493/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨347, true, (230759/1000000)⟩, ⟨248, true, (107381/1000000)⟩, ⟨48, true, (62467/500000)⟩, ⟨269, true, (84323/500000)⟩, ⟨126, true, (183827/1000000)⟩, ⟨29, true, (7107/62500)⟩, ⟨569, true, (348493/1000000)⟩, ⟨146, true, (411707/1000000)⟩, ⟨349, true, (459279/1000000)⟩, ⟨134, true, (478447/1000000)⟩, ⟨259, true, (458377/1000000)⟩, ⟨258, true, (358929/1000000)⟩, ⟨247, false, (273271/500000)⟩, ⟨146, false, (298083/500000)⟩, ⟨237, true, (145953/500000)⟩, ⟨15, true, (196663/500000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨37, true, (158699/500000)⟩, ⟨249, true, (717491/1000000)⟩, ⟨124, true, (744717/1000000)⟩, ⟨127, true, (929/4000)⟩, ⟨579, true, (132681/1000000)⟩, ⟨27, true, (140347/1000000)⟩, ⟨17, true, (931/5000)⟩, ⟨457, true, (102547/1000000)⟩, ⟨127, false, (384599/1000000)⟩, ⟨17, false, (14657/40000)⟩, ⟨16, true, (46161/250000)⟩, ⟨679, true, (20947/200000)⟩, ⟨278, true, (329549/1000000)⟩, ⟨267, true, (52953/500000)⟩, ⟨247, true, (394193/1000000)⟩, ⟨468, true, (25527/250000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨13, true, (391383/1000000)⟩, ⟨245, true, (48783/125000)⟩, ⟨49, true, (98839/200000)⟩, ⟨24, true, (61417/200000)⟩, ⟨157, true, (57063/500000)⟩, ⟨257, true, (18957/125000)⟩, ⟨279, true, (4351/25000)⟩, ⟨137, true, (38821/250000)⟩, ⟨149, true, (52009/500000)⟩, ⟨358, true, (29411/250000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨59, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 32, 33, 34, 38, 39, 40, 42, 44, 45, 51, 53, 56, 57, 58, 59, 63, 64, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [9, 69, 75, 70, 47], ⟨148, true, (3129/25000)⟩⟩, ⟨.polynomial 85, [76, 69, 9, 70, 48], ⟨489, true, (5643/50000)⟩⟩, ⟨.polynomial 8, [89, 44, 83, 21, 60], ⟨129, true, (52831/500000)⟩⟩, ⟨.polynomial 79, [37, 67, 84, 44, 29], ⟨139, true, (69373/500000)⟩⟩, ⟨.polynomial 73, [35, 68, 44, 71, 29], ⟨479, true, (34351/250000)⟩⟩, ⟨.polynomial 11, [23, 70, 2, 73, 54], ⟨149, true, (833/8000)⟩⟩, ⟨.polynomial 12, [70, 90, 77, 21, 2, 88, 62], ⟨137, true, (155961/1000000)⟩⟩, ⟨.polynomial 57, [42, 30, 77, 29, 26, 89, 57], ⟨47, true, (198567/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (198567/1000000)⟩, ⟨137, true, (155961/1000000)⟩, ⟨149, true, (833/8000)⟩, ⟨479, true, (34351/250000)⟩, ⟨139, true, (69373/500000)⟩, ⟨129, true, (52831/500000)⟩, ⟨489, true, (5643/50000)⟩, ⟨148, true, (3129/25000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 16, [40, 95, 88, 27, 10, 12, 56], ⟨46, true, (60807/500000)⟩⟩, ⟨.polynomial 17, [44, 82, 86, 18, 87, 83, 63], ⟨456, true, (20471/100000)⟩⟩, ⟨.polynomial 58, [29, 43, 9, 89, 11, 83, 58], ⟨346, true, (136989/1000000)⟩⟩, ⟨.polynomial 21, [95, 78, 93, 20, 28, 81, 69], ⟨357, true, (184343/1000000)⟩⟩, ⟨.polynomial 61, [42, 6, 40, 31, 15, 79, 25], ⟨279, true, (87819/500000)⟩⟩, ⟨.polynomial 86, [52, 11, 42, 81, 24, 8, 64], ⟨578, true, (55443/500000)⟩⟩, ⟨.polynomial 82, [51, 20, 50, 91, 19, 4, 65], ⟨56, true, (201317/1000000)⟩⟩, ⟨.polynomial 23, [52, 53, 34, 97, 102, 39, 73], ⟨257, true, (152393/1000000)⟩⟩]
def state58 : List Endpoint := [⟨257, true, (152393/1000000)⟩, ⟨56, true, (201317/1000000)⟩, ⟨578, true, (55443/500000)⟩, ⟨279, true, (87819/500000)⟩, ⟨357, true, (184343/1000000)⟩, ⟨346, true, (136989/1000000)⟩, ⟨456, true, (20471/100000)⟩, ⟨46, true, (60807/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 78, [91, 43, 18, 89, 32, 23, 78], ⟨168, true, (195591/1000000)⟩⟩, ⟨.polynomial 62, [52, 81, 85, 37, 27, 84, 68], ⟨157, true, (1794/15625)⟩⟩, ⟨.polynomial 25, [102, 82, 33, 89, 52, 39, 63], ⟨79, true, (1619/10000)⟩⟩, ⟨.polynomial 26, [105, 10, 97], ⟨24, true, (153807/500000)⟩⟩, ⟨.polynomial 64, [103, 11, 9], ⟨34, true, (351603/1000000)⟩⟩, ⟨.polynomial 28, [13, 44, 88], ⟨14, true, (477767/1000000)⟩⟩, ⟨.polynomial 80, [14, 3, 17], ⟨49, true, (497871/1000000)⟩⟩, ⟨.polynomial 65, [105, 46, 5], ⟨15, true, (12313/31250)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (12313/31250)⟩, ⟨49, true, (497871/1000000)⟩, ⟨14, true, (477767/1000000)⟩, ⟨34, true, (351603/1000000)⟩, ⟨24, true, (153807/500000)⟩, ⟨79, true, (1619/10000)⟩, ⟨157, true, (1794/15625)⟩, ⟨168, true, (195591/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 30, [102, 101, 14], ⟨245, true, (39071/100000)⟩⟩, ⟨.polynomial 74, [77, 103, 29], ⟨146, false, (118993/200000)⟩⟩, ⟨.polynomial 75, [57, 77, 13], ⟨479, false, (76419/250000)⟩⟩, ⟨.polynomial 66, [31, 103, 10], ⟨128, true, (236209/500000)⟩⟩, ⟨.polynomial 83, [28, 21, 95], ⟨134, true, (11993/25000)⟩⟩, ⟨.polynomial 68, [43, 41], ⟨234, true, (67977/500000)⟩⟩, ⟨.polynomial 69, [6], ⟨13, true, (12313/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 75, 16, 114, 112, 27, 96], ⟨169, true, (3241/31250)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (3241/31250)⟩, ⟨13, true, (12313/31250)⟩, ⟨234, true, (67977/500000)⟩, ⟨134, true, (11993/25000)⟩, ⟨128, true, (236209/500000)⟩, ⟨479, false, (76419/250000)⟩, ⟨146, false, (118993/200000)⟩, ⟨245, true, (39071/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨169, true, (3241/31250)⟩, ⟨13, true, (12313/31250)⟩, ⟨234, true, (67977/500000)⟩, ⟨134, true, (11993/25000)⟩, ⟨128, true, (236209/500000)⟩, ⟨479, false, (76419/250000)⟩, ⟨146, false, (118993/200000)⟩, ⟨245, true, (39071/100000)⟩, ⟨15, true, (12313/31250)⟩, ⟨49, true, (497871/1000000)⟩, ⟨14, true, (477767/1000000)⟩, ⟨34, true, (351603/1000000)⟩, ⟨24, true, (153807/500000)⟩, ⟨157, true, (1794/15625)⟩, ⟨257, true, (152393/1000000)⟩, ⟨578, true, (55443/500000)⟩, ⟨279, true, (87819/500000)⟩, ⟨357, true, (184343/1000000)⟩, ⟨456, true, (20471/100000)⟩, ⟨46, true, (60807/500000)⟩, ⟨47, true, (198567/1000000)⟩, ⟨137, true, (155961/1000000)⟩, ⟨149, true, (833/8000)⟩, ⟨479, true, (34351/250000)⟩, ⟨129, true, (52831/500000)⟩, ⟨148, true, (3129/25000)⟩, ⟨48, true, (62467/500000)⟩, ⟨126, true, (183827/1000000)⟩, ⟨569, true, (348493/1000000)⟩, ⟨146, true, (411707/1000000)⟩, ⟨258, true, (358929/1000000)⟩, ⟨247, false, (273271/500000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨37, true, (158699/500000)⟩, ⟨124, true, (744717/1000000)⟩, ⟨127, true, (929/4000)⟩, ⟨27, true, (140347/1000000)⟩, ⟨17, true, (931/5000)⟩, ⟨16, true, (46161/250000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨358, true, (29411/250000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 34, 36, 38, 39, 43, 44, 48, 49, 51, 52, 54, 55, 59, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 69, 38, 79, 26, 71, 25], ⟨468, true, (102281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [56, 40, 77, 80, 79, 18, 16], ⟨567, true, (11123/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 15, 39, 80, 14, 9, 36], ⟨247, true, (98751/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 16, 40, 81, 85, 76, 30], ⟨267, true, (13269/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [57, 17, 41, 82, 85, 34, 8], ⟨278, true, (330183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 18, 42, 83, 24, 23, 34], ⟨467, true, (37543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [58, 47, 79, 81, 42, 39, 84], ⟨67, true, (32887/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [58, 76, 34, 82, 37, 47, 69], ⟨568, true, (17293/100000)⟩⟩]
def state61 : List Endpoint := [⟨568, true, (17293/100000)⟩, ⟨67, true, (32887/250000)⟩, ⟨467, true, (37543/200000)⟩, ⟨278, true, (330183/1000000)⟩, ⟨267, true, (13269/125000)⟩, ⟨247, true, (98751/250000)⟩, ⟨567, true, (11123/100000)⟩, ⟨468, true, (102281/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 77, 35, 83, 24, 75, 68], ⟨679, true, (104967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 27, 82, 83, 92, 19, 17], ⟨16, true, (185431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [59, 73, 45, 7, 69, 64], ⟨17, false, (36573/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [60, 74, 46, 8, 60], ⟨127, false, (95947/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 75, 47, 9, 14, 15], ⟨347, true, (231861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [44, 7, 9, 87, 47, 48], ⟨126, true, (92081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [45, 8, 10, 88, 62, 19], ⟨469, false, (608499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [63, 38, 31, 12, 22, 79], ⟨457, true, (103277/1000000)⟩⟩]
def state62 : List Endpoint := [⟨457, true, (103277/1000000)⟩, ⟨469, false, (608499/1000000)⟩, ⟨126, true, (92081/500000)⟩, ⟨347, true, (231861/1000000)⟩, ⟨127, false, (95947/250000)⟩, ⟨17, false, (36573/100000)⟩, ⟨16, true, (185431/1000000)⟩, ⟨679, true, (104967/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [59, 39, 83, 3, 17, 26, 93], ⟨17, true, (187479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 40, 84, 4, 86, 46, 17], ⟨167, true, (132341/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [24, 0, 12, 81, 30, 101, 100], ⟨27, true, (140737/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 1, 13, 82, 83, 80, 47], ⟨579, true, (16617/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 11, 43, 14, 54, 6, 44], ⟨127, true, (1869/8000)⟩⟩, ⟨.polynomial 36, [17, 3], ⟨124, true, (745343/1000000)⟩⟩, ⟨.polynomial 37, [18, 13], ⟨249, true, (717969/1000000)⟩⟩, ⟨.polynomial 39, [102, 16, 91], ⟨37, true, (79387/250000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (79387/250000)⟩, ⟨249, true, (717969/1000000)⟩, ⟨124, true, (745343/1000000)⟩, ⟨127, true, (1869/8000)⟩, ⟨579, true, (16617/125000)⟩, ⟨27, true, (140737/1000000)⟩, ⟨167, true, (132341/1000000)⟩, ⟨17, true, (187479/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 41, [44, 7, 87], ⟨14, true, (239523/500000)⟩⟩, ⟨.polynomial 42, [103, 8, 38], ⟨15, true, (79059/200000)⟩⟩, ⟨.polynomial 44, [101, 22, 94], ⟨237, true, (36519/125000)⟩⟩, ⟨.polynomial 70, [76, 101, 13], ⟨146, false, (59463/100000)⟩⟩, ⟨.polynomial 45, [77, 7, 91], ⟨247, false, (545167/1000000)⟩⟩, ⟨.polynomial 47, [102, 101, 21], ⟨258, true, (35893/100000)⟩⟩, ⟨.polynomial 48, [44, 46, 10], ⟨259, true, (460967/1000000)⟩⟩, ⟨.polynomial 71, [18, 52, 94], ⟨134, true, (240411/500000)⟩⟩]
def state64 : List Endpoint := [⟨134, true, (240411/500000)⟩, ⟨259, true, (460967/1000000)⟩, ⟨258, true, (35893/100000)⟩, ⟨247, false, (545167/1000000)⟩, ⟨146, false, (59463/100000)⟩, ⟨237, true, (36519/125000)⟩, ⟨15, true, (79059/200000)⟩, ⟨14, true, (239523/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [19, 99, 55], ⟨349, true, (92453/200000)⟩⟩, ⟨.polynomial 50, [96, 27, 15], ⟨146, true, (6454/15625)⟩⟩, ⟨.polynomial 51, [32, 14, 25], ⟨569, true, (349133/1000000)⟩⟩, ⟨.polynomial 1, [47, 59, 118, 12, 84], ⟨29, true, (113873/1000000)⟩⟩, ⟨.polynomial 55, [14, 32, 110, 15, 7], ⟨126, true, (184983/1000000)⟩⟩, ⟨.polynomial 72, [111, 53, 14, 33, 8], ⟨269, true, (169761/1000000)⟩⟩, ⟨.polynomial 76, [50, 104, 13, 45, 87], ⟨45, true, (261981/1000000)⟩⟩, ⟨.polynomial 77, [50, 104, 0, 110, 83], ⟨48, true, (31347/250000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (31347/250000)⟩, ⟨45, true, (261981/1000000)⟩, ⟨269, true, (169761/1000000)⟩, ⟨126, true, (184983/1000000)⟩, ⟨29, true, (113873/1000000)⟩, ⟨569, true, (349133/1000000)⟩, ⟨146, true, (6454/15625)⟩, ⟨349, true, (92453/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨48, true, (31347/250000)⟩, ⟨269, true, (169761/1000000)⟩, ⟨126, true, (184983/1000000)⟩, ⟨29, true, (113873/1000000)⟩, ⟨569, true, (349133/1000000)⟩, ⟨146, true, (6454/15625)⟩, ⟨349, true, (92453/200000)⟩, ⟨134, true, (240411/500000)⟩, ⟨259, true, (460967/1000000)⟩, ⟨258, true, (35893/100000)⟩, ⟨247, false, (545167/1000000)⟩, ⟨146, false, (59463/100000)⟩, ⟨237, true, (36519/125000)⟩, ⟨15, true, (79059/200000)⟩, ⟨37, true, (79387/250000)⟩, ⟨249, true, (717969/1000000)⟩, ⟨124, true, (745343/1000000)⟩, ⟨127, true, (1869/8000)⟩, ⟨579, true, (16617/125000)⟩, ⟨27, true, (140737/1000000)⟩, ⟨17, true, (187479/1000000)⟩, ⟨457, true, (103277/1000000)⟩, ⟨127, false, (95947/250000)⟩, ⟨17, false, (36573/100000)⟩, ⟨16, true, (185431/1000000)⟩, ⟨679, true, (104967/1000000)⟩, ⟨467, true, (37543/200000)⟩, ⟨278, true, (330183/1000000)⟩, ⟨267, true, (13269/125000)⟩, ⟨247, true, (98751/250000)⟩, ⟨468, true, (102281/1000000)⟩, ⟨13, true, (12313/31250)⟩, ⟨234, true, (67977/500000)⟩, ⟨245, true, (39071/100000)⟩, ⟨49, true, (497871/1000000)⟩, ⟨24, true, (153807/500000)⟩, ⟨157, true, (1794/15625)⟩, ⟨257, true, (152393/1000000)⟩, ⟨279, true, (87819/500000)⟩, ⟨137, true, (155961/1000000)⟩, ⟨149, true, (833/8000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨358, true, (29411/250000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨34, false, (400724876181/500000000000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (544909/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 31, 34, 35, 36, 37, 39, 41, 42, 47, 49, 52, 53, 54, 56, 61, 62, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [32, 68, 33, 74, 47], ⟨248, true, (53813/500000)⟩⟩, ⟨.polynomial 81, [33, 67, 30, 8, 53], ⟨347, true, (5809/25000)⟩⟩, ⟨.polynomial 7, [9, 70, 76, 71, 49], ⟨148, true, (25129/200000)⟩⟩, ⟨.polynomial 85, [77, 70, 9, 71, 50], ⟨489, true, (113471/1000000)⟩⟩, ⟨.polynomial 8, [90, 44, 84, 20, 61], ⟨129, true, (105753/1000000)⟩⟩, ⟨.polynomial 79, [36, 68, 85, 44, 28], ⟨139, true, (139851/1000000)⟩⟩, ⟨.polynomial 73, [35, 69, 44, 72, 28], ⟨479, true, (69139/500000)⟩⟩, ⟨.polynomial 11, [22, 71, 2, 74, 56], ⟨149, true, (104197/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (104197/1000000)⟩, ⟨479, true, (69139/500000)⟩, ⟨139, true, (139851/1000000)⟩, ⟨129, true, (105753/1000000)⟩, ⟨489, true, (113471/1000000)⟩, ⟨148, true, (25129/200000)⟩, ⟨347, true, (5809/25000)⟩, ⟨248, true, (53813/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [41, 28, 77, 27, 24, 89, 58], ⟨47, true, (199423/1000000)⟩⟩, ⟨.polynomial 87, [72, 41, 79, 25, 3, 38, 60], ⟨137, true, (156711/1000000)⟩⟩, ⟨.polynomial 16, [40, 96, 89, 26, 10, 12, 58], ⟨46, true, (15247/125000)⟩⟩, ⟨.polynomial 17, [44, 83, 87, 18, 88, 84, 65], ⟨456, true, (205119/1000000)⟩⟩, ⟨.polynomial 58, [28, 54, 9, 90, 11, 84, 60], ⟨346, true, (34291/250000)⟩⟩, ⟨.polynomial 21, [96, 79, 94, 20, 27, 82, 70], ⟨357, true, (92333/500000)⟩⟩, ⟨.polynomial 61, [42, 6, 39, 30, 15, 80, 25], ⟨279, true, (176723/1000000)⟩⟩, ⟨.polynomial 86, [52, 11, 42, 82, 24, 8, 66], ⟨578, true, (55757/500000)⟩⟩]
def state67 : List Endpoint := [⟨578, true, (55757/500000)⟩, ⟨279, true, (176723/1000000)⟩, ⟨357, true, (92333/500000)⟩, ⟨346, true, (34291/250000)⟩, ⟨456, true, (205119/1000000)⟩, ⟨46, true, (15247/125000)⟩, ⟨137, true, (156711/1000000)⟩, ⟨47, true, (199423/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 82, [51, 20, 50, 92, 19, 4, 67], ⟨56, true, (101117/500000)⟩⟩, ⟨.polynomial 23, [52, 53, 33, 98, 103, 38, 74], ⟨257, true, (152927/1000000)⟩⟩, ⟨.polynomial 78, [92, 42, 18, 90, 59, 23, 79], ⟨168, true, (196259/1000000)⟩⟩, ⟨.polynomial 62, [52, 82, 86, 36, 27, 85, 70], ⟨157, true, (23057/200000)⟩⟩, ⟨.polynomial 25, [103, 83, 33, 90, 51, 38, 65], ⟨79, true, (40659/250000)⟩⟩, ⟨.polynomial 26, [106, 10, 98], ⟨24, true, (38497/125000)⟩⟩, ⟨.polynomial 64, [104, 11, 9], ⟨34, true, (17607/50000)⟩⟩, ⟨.polynomial 28, [14, 43, 89], ⟨14, true, (239951/500000)⟩⟩]
def state68 : List Endpoint := [⟨14, true, (239951/500000)⟩, ⟨34, true, (17607/50000)⟩, ⟨24, true, (38497/125000)⟩, ⟨79, true, (40659/250000)⟩, ⟨157, true, (23057/200000)⟩, ⟨168, true, (196259/1000000)⟩, ⟨257, true, (152927/1000000)⟩, ⟨56, true, (101117/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 80, [15, 3, 17], ⟨49, true, (500337/1000000)⟩⟩, ⟨.polynomial 65, [106, 45, 5], ⟨15, true, (98941/250000)⟩⟩, ⟨.polynomial 30, [103, 102, 14], ⟨245, true, (391119/1000000)⟩⟩, ⟨.polynomial 74, [79, 104, 29], ⟨146, false, (593809/1000000)⟩⟩, ⟨.polynomial 75, [57, 79, 13], ⟨479, false, (15189/50000)⟩⟩, ⟨.polynomial 66, [31, 104, 10], ⟨128, true, (237121/500000)⟩⟩, ⟨.polynomial 83, [28, 20, 96], ⟨134, true, (482071/1000000)⟩⟩, ⟨.polynomial 34, [57, 24, 56], ⟨469, true, (5387/12500)⟩⟩]
def state69 : List Endpoint := [⟨469, true, (5387/12500)⟩, ⟨134, true, (482071/1000000)⟩, ⟨128, true, (237121/500000)⟩, ⟨479, false, (15189/50000)⟩, ⟨146, false, (593809/1000000)⟩, ⟨245, true, (391119/1000000)⟩, ⟨15, true, (98941/250000)⟩, ⟨49, true, (500337/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨469, true, (5387/12500)⟩, ⟨134, true, (482071/1000000)⟩, ⟨128, true, (237121/500000)⟩, ⟨479, false, (15189/50000)⟩, ⟨146, false, (593809/1000000)⟩, ⟨245, true, (391119/1000000)⟩, ⟨15, true, (98941/250000)⟩, ⟨49, true, (500337/1000000)⟩, ⟨14, true, (239951/500000)⟩, ⟨34, true, (17607/50000)⟩, ⟨24, true, (38497/125000)⟩, ⟨157, true, (23057/200000)⟩, ⟨257, true, (152927/1000000)⟩, ⟨56, true, (101117/500000)⟩, ⟨578, true, (55757/500000)⟩, ⟨279, true, (176723/1000000)⟩, ⟨357, true, (92333/500000)⟩, ⟨456, true, (205119/1000000)⟩, ⟨46, true, (15247/125000)⟩, ⟨137, true, (156711/1000000)⟩, ⟨47, true, (199423/1000000)⟩, ⟨149, true, (104197/1000000)⟩, ⟨479, true, (69139/500000)⟩, ⟨139, true, (139851/1000000)⟩, ⟨129, true, (105753/1000000)⟩, ⟨148, true, (25129/200000)⟩, ⟨48, true, (31347/250000)⟩, ⟨126, true, (184983/1000000)⟩, ⟨569, true, (349133/1000000)⟩, ⟨146, true, (6454/15625)⟩, ⟨258, true, (35893/100000)⟩, ⟨247, false, (545167/1000000)⟩, ⟨237, true, (36519/125000)⟩, ⟨37, true, (79387/250000)⟩, ⟨249, true, (717969/1000000)⟩, ⟨124, true, (745343/1000000)⟩, ⟨127, true, (1869/8000)⟩, ⟨27, true, (140737/1000000)⟩, ⟨17, true, (187479/1000000)⟩, ⟨16, true, (185431/1000000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨358, true, (29411/250000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨235, false, (735201/1000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨12, false, (10800239547/31250000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (354942351231/1375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 34, 36, 37, 41, 42, 44, 46, 47, 48, 49, 51, 52, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 68, [32, 31], ⟨234, true, (136461/1000000)⟩⟩, ⟨.polynomial 69, [7], ⟨13, true, (98941/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 45, 15, 81, 79, 25, 64], ⟨169, true, (104021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 73, 42, 82, 29, 74, 28], ⟨468, true, (102417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [61, 45, 80, 83, 82, 20, 18], ⟨567, true, (111389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 16, 43, 83, 15, 10, 40], ⟨247, true, (395583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 17, 44, 84, 88, 79, 33], ⟨267, true, (1329/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [62, 18, 45, 85, 88, 37, 9], ⟨278, true, (330607/1000000)⟩⟩]
def state70 : List Endpoint := [⟨278, true, (330607/1000000)⟩, ⟨267, true, (1329/12500)⟩, ⟨247, true, (395583/1000000)⟩, ⟨567, true, (111389/1000000)⟩, ⟨468, true, (102417/1000000)⟩, ⟨169, true, (104021/1000000)⟩, ⟨13, true, (98941/250000)⟩, ⟨234, true, (136461/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 19, 46, 86, 26, 25, 37], ⟨467, true, (188399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [63, 52, 82, 84, 46, 42, 87], ⟨67, true, (131651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [63, 80, 37, 85, 40, 52, 73], ⟨568, true, (172931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 81, 38, 86, 26, 79, 72], ⟨679, true, (26281/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 29, 85, 86, 95, 20, 18], ⟨16, true, (92977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [64, 77, 49, 7, 73, 69], ⟨17, false, (182617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 78, 50, 8, 65], ⟨127, false, (383209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [66, 79, 51, 9, 14, 16], ⟨347, true, (233301/1000000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (233301/1000000)⟩, ⟨127, false, (383209/1000000)⟩, ⟨17, false, (182617/500000)⟩, ⟨16, true, (92977/500000)⟩, ⟨679, true, (26281/250000)⟩, ⟨568, true, (172931/1000000)⟩, ⟨67, true, (131651/1000000)⟩, ⟨467, true, (188399/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [47, 7, 9, 90, 51, 52], ⟨126, true, (46303/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [48, 8, 10, 91, 51, 32], ⟨269, true, (170167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [49, 9, 11, 92, 68, 21], ⟨469, false, (607233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [69, 19, 1, 93, 69], ⟨269, false, (351547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [70, 42, 35, 14, 25, 85], ⟨457, true, (103793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 43, 89, 5, 19, 29, 98], ⟨17, true, (9417/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 44, 90, 6, 92, 51, 19], ⟨167, true, (66301/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 0, 14, 87, 33, 106, 105], ⟨27, true, (28201/200000)⟩⟩]
def state72 : List Endpoint := [⟨27, true, (28201/200000)⟩, ⟨167, true, (66301/500000)⟩, ⟨17, true, (9417/50000)⟩, ⟨457, true, (103793/1000000)⟩, ⟨269, false, (351547/1000000)⟩, ⟨469, false, (607233/1000000)⟩, ⟨269, true, (170167/1000000)⟩, ⟨126, true, (46303/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨27, true, (28201/200000)⟩, ⟨167, true, (66301/500000)⟩, ⟨17, true, (9417/50000)⟩, ⟨457, true, (103793/1000000)⟩, ⟨269, false, (351547/1000000)⟩, ⟨469, false, (607233/1000000)⟩, ⟨126, true, (46303/250000)⟩, ⟨347, true, (233301/1000000)⟩, ⟨127, false, (383209/1000000)⟩, ⟨17, false, (182617/500000)⟩, ⟨16, true, (92977/500000)⟩, ⟨679, true, (26281/250000)⟩, ⟨568, true, (172931/1000000)⟩, ⟨67, true, (131651/1000000)⟩, ⟨467, true, (188399/1000000)⟩, ⟨278, true, (330607/1000000)⟩, ⟨267, true, (1329/12500)⟩, ⟨247, true, (395583/1000000)⟩, ⟨567, true, (111389/1000000)⟩, ⟨468, true, (102417/1000000)⟩, ⟨13, true, (98941/250000)⟩, ⟨234, true, (136461/1000000)⟩, ⟨146, false, (593809/1000000)⟩, ⟨245, true, (391119/1000000)⟩, ⟨49, true, (500337/1000000)⟩, ⟨34, true, (17607/50000)⟩, ⟨24, true, (38497/125000)⟩, ⟨157, true, (23057/200000)⟩, ⟨257, true, (152927/1000000)⟩, ⟨279, true, (176723/1000000)⟩, ⟨137, true, (156711/1000000)⟩, ⟨47, true, (199423/1000000)⟩, ⟨149, true, (104197/1000000)⟩, ⟨479, true, (69139/500000)⟩, ⟨129, true, (105753/1000000)⟩, ⟨569, true, (349133/1000000)⟩, ⟨124, true, (745343/1000000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 28, 29, 31, 33, 34, 35, 36, 39, 43, 44, 45, 46, 48, 52, 59, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 1, 14, 56, 57, 55, 35], ⟨579, true, (66557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 12, 34, 15, 37, 7, 35], ⟨127, true, (58643/250000)⟩⟩, ⟨.polynomial 36, [18, 3], ⟨124, true, (186443/250000)⟩⟩, ⟨.polynomial 37, [19, 14], ⟨249, true, (359147/500000)⟩⟩, ⟨.polynomial 39, [75, 17, 65], ⟨37, true, (317651/1000000)⟩⟩, ⟨.polynomial 41, [36, 7, 61], ⟨14, true, (480763/1000000)⟩⟩, ⟨.polynomial 44, [73, 22, 67], ⟨237, true, (1827/6250)⟩⟩, ⟨.polynomial 70, [54, 73, 13], ⟨146, false, (29679/50000)⟩⟩]
def state73 : List Endpoint := [⟨146, false, (29679/50000)⟩, ⟨237, true, (1827/6250)⟩, ⟨14, true, (480763/1000000)⟩, ⟨37, true, (317651/1000000)⟩, ⟨249, true, (359147/500000)⟩, ⟨124, true, (186443/250000)⟩, ⟨127, true, (58643/250000)⟩, ⟨579, true, (66557/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 45, [55, 6, 64], ⟨247, false, (27211/50000)⟩⟩, ⟨.polynomial 47, [74, 73, 21], ⟨258, true, (358931/1000000)⟩⟩, ⟨.polynomial 48, [38, 39, 9], ⟨259, true, (115691/250000)⟩⟩, ⟨.polynomial 71, [18, 41, 67], ⟨134, true, (120753/250000)⟩⟩, ⟨.polynomial 84, [19, 72, 45], ⟨349, true, (464579/1000000)⟩⟩, ⟨.polynomial 50, [69, 27, 14], ⟨146, true, (414001/1000000)⟩⟩, ⟨.polynomial 88, [28, 47, 25], ⟨469, true, (431801/1000000)⟩⟩, ⟨.polynomial 51, [33, 14, 26], ⟨569, true, (349627/1000000)⟩⟩]
def state74 : List Endpoint := [⟨569, true, (349627/1000000)⟩, ⟨469, true, (431801/1000000)⟩, ⟨146, true, (414001/1000000)⟩, ⟨349, true, (464579/1000000)⟩, ⟨134, true, (120753/250000)⟩, ⟨259, true, (115691/250000)⟩, ⟨258, true, (358931/1000000)⟩, ⟨247, false, (27211/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 1, [42, 50, 90, 12, 63], ⟨29, true, (1781/15625)⟩⟩, ⟨.polynomial 55, [14, 33, 83, 15, 8], ⟨126, true, (9289/50000)⟩⟩, ⟨.polynomial 72, [84, 47, 14, 34, 9], ⟨269, true, (170527/1000000)⟩⟩, ⟨.polynomial 76, [45, 78, 13, 42, 66], ⟨45, true, (32879/125000)⟩⟩, ⟨.polynomial 77, [45, 78, 0, 83, 62], ⟨48, true, (125713/1000000)⟩⟩, ⟨.polynomial 56, [42, 79, 44, 84, 63], ⟨248, true, (107813/1000000)⟩⟩, ⟨.polynomial 81, [43, 78, 39, 10, 69], ⟨347, true, (3652/15625)⟩⟩, ⟨.polynomial 7, [11, 81, 86, 82, 65], ⟨148, true, (31523/250000)⟩⟩]
def state75 : List Endpoint := [⟨148, true, (31523/250000)⟩, ⟨347, true, (3652/15625)⟩, ⟨248, true, (107813/1000000)⟩, ⟨48, true, (125713/1000000)⟩, ⟨45, true, (32879/125000)⟩, ⟨269, true, (170527/1000000)⟩, ⟨126, true, (9289/50000)⟩, ⟨29, true, (1781/15625)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 85, [87, 81, 11, 82, 66], ⟨489, true, (113943/1000000)⟩⟩, ⟨.polynomial 8, [99, 57, 94, 22, 75], ⟨129, true, (13227/125000)⟩⟩, ⟨.polynomial 79, [46, 80, 95, 56, 35], ⟨139, true, (140677/1000000)⟩⟩, ⟨.polynomial 89, [93, 11, 92, 12, 31], ⟨456, true, (103361/500000)⟩⟩, ⟨.polynomial 73, [45, 82, 57, 84, 36], ⟨479, true, (138891/1000000)⟩⟩, ⟨.polynomial 11, [25, 84, 3, 86, 73], ⟨149, true, (52123/500000)⟩⟩, ⟨.polynomial 57, [53, 32, 89, 30, 27, 100, 75], ⟨47, true, (50007/250000)⟩⟩, ⟨.polynomial 87, [85, 52, 91, 28, 4, 48, 77], ⟨137, true, (39319/250000)⟩⟩]
def state76 : List Endpoint := [⟨137, true, (39319/250000)⟩, ⟨47, true, (50007/250000)⟩, ⟨149, true, (52123/500000)⟩, ⟨479, true, (138891/1000000)⟩, ⟨456, true, (103361/500000)⟩, ⟨139, true, (140677/1000000)⟩, ⟨129, true, (13227/125000)⟩, ⟨489, true, (113943/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 16, [51, 106, 100, 29, 11, 14, 75], ⟨46, true, (12223/100000)⟩⟩, ⟨.polynomial 58, [30, 71, 9, 100, 11, 95, 76], ⟨346, true, (68649/500000)⟩⟩, ⟨.polynomial 21, [106, 90, 104, 22, 29, 93, 84], ⟨357, true, (184957/1000000)⟩⟩, ⟨.polynomial 61, [51, 5, 46, 32, 16, 91, 27], ⟨279, true, (177467/1000000)⟩⟩, ⟨.polynomial 86, [64, 11, 51, 93, 26, 7, 82], ⟨578, true, (55981/500000)⟩⟩, ⟨.polynomial 82, [63, 21, 61, 102, 20, 9, 83], ⟨56, true, (203049/1000000)⟩⟩, ⟨.polynomial 23, [64, 65, 35, 108, 112, 41, 88], ⟨257, true, (76647/500000)⟩⟩, ⟨.polynomial 62, [62, 93, 96, 37, 28, 95, 85], ⟨157, true, (5781/50000)⟩⟩]
def state77 : List Endpoint := [⟨157, true, (5781/50000)⟩, ⟨257, true, (76647/500000)⟩, ⟨56, true, (203049/1000000)⟩, ⟨578, true, (55981/500000)⟩, ⟨279, true, (177467/1000000)⟩, ⟨357, true, (184957/1000000)⟩, ⟨346, true, (68649/500000)⟩, ⟨46, true, (12223/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨157, true, (5781/50000)⟩, ⟨257, true, (76647/500000)⟩, ⟨56, true, (203049/1000000)⟩, ⟨578, true, (55981/500000)⟩, ⟨279, true, (177467/1000000)⟩, ⟨357, true, (184957/1000000)⟩, ⟨346, true, (68649/500000)⟩, ⟨46, true, (12223/100000)⟩, ⟨137, true, (39319/250000)⟩, ⟨47, true, (50007/250000)⟩, ⟨149, true, (52123/500000)⟩, ⟨479, true, (138891/1000000)⟩, ⟨456, true, (103361/500000)⟩, ⟨139, true, (140677/1000000)⟩, ⟨129, true, (13227/125000)⟩, ⟨148, true, (31523/250000)⟩, ⟨347, true, (3652/15625)⟩, ⟨48, true, (125713/1000000)⟩, ⟨126, true, (9289/50000)⟩, ⟨569, true, (349627/1000000)⟩, ⟨146, true, (414001/1000000)⟩, ⟨247, false, (27211/50000)⟩, ⟨237, true, (1827/6250)⟩, ⟨249, true, (359147/500000)⟩, ⟨124, true, (186443/250000)⟩, ⟨127, true, (58643/250000)⟩, ⟨17, true, (9417/50000)⟩, ⟨16, true, (92977/500000)⟩, ⟨679, true, (26281/250000)⟩, ⟨467, true, (188399/1000000)⟩, ⟨247, true, (395583/1000000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨368, true, (124819/1000000)⟩, ⟨356, true, (78909/500000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨123, false, (80275861989/125000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨38, false, (278600107163/500000000000)⟩, ⟨13, false, (20069126583/31250000000)⟩, ⟨35, false, (429847/500000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 22, 24, 26, 31, 33, 36, 37, 38, 42, 50, 51, 54, 57, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 26, [65, 7, 58], ⟨24, true, (30823/100000)⟩⟩, ⟨.polynomial 64, [64, 8, 7], ⟨34, true, (22033/62500)⟩⟩, ⟨.polynomial 28, [11, 28, 52], ⟨14, true, (60171/125000)⟩⟩, ⟨.polynomial 65, [65, 29, 3], ⟨15, true, (2481/6250)⟩⟩, ⟨.polynomial 30, [62, 61, 16], ⟨245, true, (196361/500000)⟩⟩, ⟨.polynomial 74, [46, 63, 23], ⟨146, false, (148253/250000)⟩⟩, ⟨.polynomial 75, [36, 46, 10], ⟨479, false, (302457/1000000)⟩⟩, ⟨.polynomial 83, [23, 15, 57], ⟨134, true, (121001/250000)⟩⟩]
def state78 : List Endpoint := [⟨134, true, (121001/250000)⟩, ⟨479, false, (302457/1000000)⟩, ⟨146, false, (148253/250000)⟩, ⟨245, true, (196361/500000)⟩, ⟨15, true, (2481/6250)⟩, ⟨14, true, (60171/125000)⟩, ⟨34, true, (22033/62500)⟩, ⟨24, true, (30823/100000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 34, [37, 19, 36], ⟨469, true, (216207/500000)⟩⟩, ⟨.polynomial 68, [31, 30], ⟨234, true, (13681/100000)⟩⟩, ⟨.polynomial 69, [6], ⟨13, true, (2481/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 44, 13, 74, 72, 24, 60], ⟨169, true, (5213/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 67, 39, 75, 29, 68, 27], ⟨468, true, (102529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [58, 45, 73, 76, 75, 18, 16], ⟨567, true, (111513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [57, 14, 40, 76, 13, 9, 38], ⟨247, true, (39637/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 15, 41, 77, 80, 72, 33], ⟨267, true, (21287/200000)⟩⟩]
def state79 : List Endpoint := [⟨267, true, (21287/200000)⟩, ⟨247, true, (39637/100000)⟩, ⟨567, true, (111513/1000000)⟩, ⟨468, true, (102529/1000000)⟩, ⟨169, true, (5213/50000)⟩, ⟨13, true, (2481/6250)⟩, ⟨234, true, (13681/100000)⟩, ⟨469, true, (216207/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 16, 42, 78, 23, 28, 36], ⟨467, true, (9463/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 72, 35, 76, 21, 71, 65], ⟨679, true, (105231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [59, 68, 43, 3, 8, 10], ⟨347, true, (58663/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 2, 3, 77, 43, 44], ⟨126, true, (92969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 3, 4, 78, 43, 24], ⟨269, true, (85403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [42, 4, 5, 79, 61, 14], ⟨469, false, (121271/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [62, 13, 1, 80, 62], ⟨269, false, (350093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [63, 34, 27, 8, 18, 74], ⟨457, true, (20881/200000)⟩⟩]
def state80 : List Endpoint := [⟨457, true, (20881/200000)⟩, ⟨269, false, (350093/1000000)⟩, ⟨469, false, (121271/200000)⟩, ⟨269, true, (85403/500000)⟩, ⟨126, true, (92969/500000)⟩, ⟨347, true, (58663/250000)⟩, ⟨679, true, (105231/1000000)⟩, ⟨467, true, (9463/50000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨457, true, (20881/200000)⟩, ⟨269, false, (350093/1000000)⟩, ⟨469, false, (121271/200000)⟩, ⟨126, true, (92969/500000)⟩, ⟨347, true, (58663/250000)⟩, ⟨679, true, (105231/1000000)⟩, ⟨467, true, (9463/50000)⟩, ⟨267, true, (21287/200000)⟩, ⟨567, true, (111513/1000000)⟩, ⟨468, true, (102529/1000000)⟩, ⟨169, true, (5213/50000)⟩, ⟨13, true, (2481/6250)⟩, ⟨146, false, (148253/250000)⟩, ⟨245, true, (196361/500000)⟩, ⟨14, true, (60171/125000)⟩, ⟨34, true, (22033/62500)⟩, ⟨24, true, (30823/100000)⟩, ⟨157, true, (5781/50000)⟩, ⟨257, true, (76647/500000)⟩, ⟨279, true, (177467/1000000)⟩, ⟨47, true, (50007/250000)⟩, ⟨149, true, (52123/500000)⟩, ⟨479, true, (138891/1000000)⟩, ⟨129, true, (13227/125000)⟩, ⟨569, true, (349627/1000000)⟩, ⟨146, true, (414001/1000000)⟩, ⟨124, true, (186443/250000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨349, false, (12758126761/15625000000)⟩, ⟨345, false, (455091/1000000)⟩, ⟨128, false, (575039972289/687500000000)⟩, ⟨259, false, (735201/1000000)⟩, ⟨125, false, (12648003009/15625000000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨124, false, (435895877863/500000000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67008776281/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 18, 19, 21, 22, 23, 24, 25, 28, 33, 34, 35, 38, 43, 44, 48, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 22, 44, 4, 11, 14, 51], ⟨17, true, (94469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [30, 23, 45, 5, 46, 26, 11], ⟨167, true, (132797/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [14, 0, 8, 42, 18, 58, 57], ⟨27, true, (141197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 1, 9, 43, 44, 42, 27], ⟨579, true, (26649/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 9, 26, 10, 30, 7, 27], ⟨127, true, (235231/1000000)⟩⟩, ⟨.polynomial 36, [12, 3], ⟨124, true, (373041/500000)⟩⟩, ⟨.polynomial 37, [13, 11], ⟨249, true, (179629/250000)⟩⟩, ⟨.polynomial 41, [27, 6, 47], ⟨14, true, (240983/500000)⟩⟩]
def state81 : List Endpoint := [⟨14, true, (240983/500000)⟩, ⟨249, true, (179629/250000)⟩, ⟨124, true, (373041/500000)⟩, ⟨127, true, (235231/1000000)⟩, ⟨579, true, (26649/200000)⟩, ⟨27, true, (141197/1000000)⟩, ⟨167, true, (132797/1000000)⟩, ⟨17, true, (94469/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 42, [60, 7, 25], ⟨15, true, (198779/500000)⟩⟩, ⟨.polynomial 70, [44, 57, 12], ⟨146, false, (296427/500000)⟩⟩, ⟨.polynomial 45, [45, 5, 50], ⟨247, false, (543561/1000000)⟩⟩, ⟨.polynomial 48, [29, 30, 7], ⟨259, true, (232003/500000)⟩⟩, ⟨.polynomial 50, [52, 18, 10], ⟨146, true, (415057/1000000)⟩⟩, ⟨.polynomial 88, [19, 35, 18], ⟨469, true, (216691/500000)⟩⟩, ⟨.polynomial 51, [22, 10, 19], ⟨569, true, (349989/1000000)⟩⟩, ⟨.polynomial 55, [9, 22, 63, 10, 4], ⟨126, true, (186337/1000000)⟩⟩]
def state82 : List Endpoint := [⟨126, true, (186337/1000000)⟩, ⟨569, true, (349989/1000000)⟩, ⟨469, true, (216691/500000)⟩, ⟨146, true, (415057/1000000)⟩, ⟨259, true, (232003/500000)⟩, ⟨247, false, (543561/1000000)⟩, ⟨146, false, (296427/500000)⟩, ⟨15, true, (198779/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 72, [64, 35, 9, 23, 5], ⟨269, true, (10691/62500)⟩⟩, ⟨.polynomial 76, [33, 60, 9, 30, 52], ⟨45, true, (264497/1000000)⟩⟩, ⟨.polynomial 77, [33, 60, 0, 64, 48], ⟨48, true, (126091/1000000)⟩⟩, ⟨.polynomial 8, [75, 40, 70, 13, 56], ⟨129, true, (5293/50000)⟩⟩, ⟨.polynomial 89, [68, 5, 67, 6, 21], ⟨456, true, (208097/1000000)⟩⟩, ⟨.polynomial 11, [14, 60, 1, 62, 53], ⟨149, true, (2607/25000)⟩⟩, ⟨.polynomial 57, [35, 21, 65, 19, 16, 74, 55], ⟨47, true, (100379/500000)⟩⟩, ⟨.polynomial 16, [32, 79, 73, 17, 4, 7, 54], ⟨46, true, (24489/200000)⟩⟩]
def state83 : List Endpoint := [⟨46, true, (24489/200000)⟩, ⟨47, true, (100379/500000)⟩, ⟨149, true, (2607/25000)⟩, ⟨456, true, (208097/1000000)⟩, ⟨129, true, (5293/50000)⟩, ⟨48, true, (126091/1000000)⟩, ⟨45, true, (264497/1000000)⟩, ⟨269, true, (10691/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨46, true, (24489/200000)⟩, ⟨47, true, (100379/500000)⟩, ⟨149, true, (2607/25000)⟩, ⟨456, true, (208097/1000000)⟩, ⟨269, true, (10691/62500)⟩, ⟨126, true, (186337/1000000)⟩, ⟨146, true, (415057/1000000)⟩, ⟨259, true, (232003/500000)⟩, ⟨247, false, (543561/1000000)⟩, ⟨146, false, (296427/500000)⟩, ⟨15, true, (198779/500000)⟩, ⟨249, true, (179629/250000)⟩, ⟨124, true, (373041/500000)⟩, ⟨127, true, (235231/1000000)⟩, ⟨579, true, (26649/200000)⟩, ⟨17, true, (94469/500000)⟩, ⟨457, true, (20881/200000)⟩, ⟨679, true, (105231/1000000)⟩, ⟨267, true, (21287/200000)⟩, ⟨13, true, (2481/6250)⟩, ⟨245, true, (196361/500000)⟩, ⟨24, true, (30823/100000)⟩, ⟨157, true, (5781/50000)⟩, ⟨38, true, (310819/1000000)⟩, ⟨135, false, (429847/500000)⟩, ⟨249, false, (875507/1000000)⟩, ⟨15, false, (20069126583/31250000000)⟩, ⟨14, false, (46689/62500)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (544909/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 29, 31, 35, 37, 40, 41, 51, 52, 58, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 61, [18, 2, 17, 12, 4, 30, 9], ⟨279, true, (177983/1000000)⟩⟩, ⟨.polynomial 23, [22, 23, 13, 41, 45, 17, 28], ⟨257, true, (76793/500000)⟩⟩, ⟨.polynomial 62, [22, 30, 33, 15, 9, 32, 27], ⟨157, true, (14499/125000)⟩⟩, ⟨.polynomial 25, [45, 31, 13, 35, 22, 17, 27], ⟨79, true, (163479/1000000)⟩⟩, ⟨.polynomial 28, [5, 19, 34], ⟨14, true, (60337/125000)⟩⟩, ⟨.polynomial 65, [45, 20, 2], ⟨15, true, (39793/100000)⟩⟩, ⟨.polynomial 29, [46, 2, 20], ⟨59, true, (97431/250000)⟩⟩, ⟨.polynomial 90, [44, 12, 40], ⟨123, true, (372337/1000000)⟩⟩]
def state84 : List Endpoint := [⟨123, true, (372337/1000000)⟩, ⟨59, true, (97431/250000)⟩, ⟨15, true, (39793/100000)⟩, ⟨14, true, (60337/125000)⟩, ⟨79, true, (163479/1000000)⟩, ⟨157, true, (14499/125000)⟩, ⟨257, true, (76793/500000)⟩, ⟨279, true, (177983/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 33, [6, 7, 22], ⟨259, true, (232407/500000)⟩⟩, ⟨.polynomial 69, [3], ⟨13, true, (39793/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [36, 7, 25, 50, 53, 45, 15], ⟨267, true, (26629/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 8, 26, 51, 11, 14, 17], ⟨467, true, (190017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 0, 1, 48, 23, 11], ⟨269, true, (171251/1000000)⟩⟩]
def state85 : List Endpoint := [⟨269, true, (171251/1000000)⟩, ⟨467, true, (190017/1000000)⟩, ⟨267, true, (26629/250000)⟩, ⟨13, true, (39793/100000)⟩, ⟨259, true, (232407/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-310819/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-39793/100000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-60337/125000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-97431/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372337/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-179629/250000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-373041/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-232407/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-171251/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-177983/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (310819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((310819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (39793/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((39793/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (60337/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((60337/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (97431/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((97431/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372337/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372337/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (179629/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((179629/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (373041/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((373041/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (232407/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((232407/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (171251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((171251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (177983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((177983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((129653/1000000),(194207/500000)), ((125557/1000000),(104659/250000)), ((590137/1000000),(42131/50000)), ((482043/1000000),(42131/50000)), ((590137/1000000),(42131/50000)), ((134817/200000),(870347/1000000)), ((148287/500000),(599477/1000000)), ((73801/500000),(12867/31250)), ((151653/500000),(516267/1000000)), ((34449/62500),(385207/500000)), ((102887/125000),1), ((127569/500000),(31657/55000)), ((125557/1000000),(61/160)), ((832281/1000000),1)]

def box0 : Box := [((15811/125000),(12213/31250)), ((124493/1000000),(216721/500000)), ((110149/200000),(429847/500000)), ((6639/15625),(429847/500000)), ((11413/20000),(429847/500000)), ((19037/31250),(109189/125000)), ((140297/500000),(628767/1000000)), ((15811/125000),(433947/1000000)), ((27191/100000),(267109/500000)), ((102123/200000),(194247/250000)), ((151469/200000),1), ((199113/1000000),(31657/55000)), ((124493/1000000),(413537/1000000)), ((76623/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(199113/1000000)⟩, ⟨1,0,false,(410639/1000000)⟩, ⟨2,0,false,(12213/31250)⟩, ⟨2,5,true,(19037/31250)⟩, ⟨3,4,true,(11413/20000)⟩, ⟨3,12,false,(413537/1000000)⟩, ⟨4,1,false,(216721/500000)⟩, ⟨4,2,true,(110149/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15811/125000),(12213/31250)), ((124493/1000000),(216721/500000)), ((110149/200000),(171843/200000)), ((6639/15625),(429847/500000)), ((589307/1000000),(429847/500000)), ((659163/1000000),(109189/125000)), ((140297/500000),(628767/1000000)), ((63289/500000),(433947/1000000)), ((27191/100000),(267109/500000)), ((102123/200000),(194247/250000)), ((381487/500000),1), ((199113/1000000),(31657/55000)), ((124493/1000000),(1234/3125)), ((816697/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(399707/500000)⟩, ⟨6,5,true,(659163/1000000)⟩, ⟨7,4,true,(589307/1000000)⟩, ⟨7,12,false,(1234/3125)⟩, ⟨8,2,false,(171843/200000)⟩, ⟨8,10,true,(381487/500000)⟩, ⟨9,13,true,(816697/1000000)⟩, ⟨10,7,true,(63289/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15811/125000),(12213/31250)), ((124493/1000000),(216721/500000)), ((589307/1000000),(171843/200000)), ((6639/15625),(429847/500000)), ((589307/1000000),(429847/500000)), ((659163/1000000),(109189/125000)), ((4621/15625),(314121/500000)), ((63289/500000),(421063/1000000)), ((75619/250000),(533099/1000000)), ((542003/1000000),(776333/1000000)), ((381487/500000),1), ((199113/1000000),(31657/55000)), ((124493/1000000),(1234/3125)), ((816697/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(314121/500000)⟩, ⟨12,6,true,(4621/15625)⟩, ⟨13,8,true,(75619/250000)⟩, ⟨14,9,false,(776333/1000000)⟩, ⟨15,8,false,(533099/1000000)⟩, ⟨15,9,true,(542003/1000000)⟩, ⟨16,7,false,(421063/1000000)⟩, ⟨17,2,true,(589307/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63289/500000),(12213/31250)), ((124523/1000000),(216721/500000)), ((589307/1000000),(171843/200000)), ((425559/1000000),(171843/200000)), ((589307/1000000),(171843/200000)), ((659163/1000000),(436711/500000)), ((4621/15625),(314121/500000)), ((63289/500000),(421063/1000000)), ((75619/250000),(533099/1000000)), ((542003/1000000),(776333/1000000)), ((381487/500000),1), ((63767/250000),(31657/55000)), ((124523/1000000),(1234/3125)), ((816697/1000000),1)]
def cutGroup3 : List Cut := [⟨17,4,false,(171843/200000)⟩, ⟨18,0,true,(63289/500000)⟩, ⟨19,3,true,(425559/1000000)⟩, ⟨20,5,false,(436711/500000)⟩, ⟨21,12,true,(124523/1000000)⟩, ⟨22,1,true,(124523/1000000)⟩, ⟨23,3,false,(171843/200000)⟩, ⟨0,11,true,(63767/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63289/500000),(195363/500000)), ((124523/1000000),(432919/1000000)), ((589307/1000000),(52879/62500)), ((240757/500000),(171843/200000)), ((589337/1000000),(171843/200000)), ((329857/500000),(436711/500000)), ((4621/15625),(314121/500000)), ((63289/500000),(421063/1000000)), ((75619/250000),(533099/1000000)), ((542003/1000000),(776333/1000000)), ((102433/125000),1), ((63767/250000),(31657/55000)), ((124523/1000000),(394401/1000000)), ((816697/1000000),1)]
def cutGroup4 : List Cut := [⟨2,0,false,(195363/500000)⟩, ⟨4,1,false,(432919/1000000)⟩, ⟨6,5,true,(329857/500000)⟩, ⟨7,4,true,(589337/1000000)⟩, ⟨7,12,false,(394401/1000000)⟩, ⟨8,2,false,(52879/62500)⟩, ⟨8,3,true,(240757/500000)⟩, ⟨8,10,true,(102433/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63289/500000),(195363/500000)), ((124523/1000000),(432919/1000000)), ((589307/1000000),(52879/62500)), ((240757/500000),(171843/200000)), ((589337/1000000),(171843/200000)), ((329857/500000),(436711/500000)), ((147887/500000),(307367/500000)), ((12889/100000),(421063/1000000)), ((151253/500000),(66563/125000)), ((135581/250000),(6209/8000)), ((102433/125000),1), ((63767/250000),(31657/55000)), ((124523/1000000),(394401/1000000)), ((204317/250000),1)]
def cutGroup5 : List Cut := [⟨9,13,true,(204317/250000)⟩, ⟨10,7,true,(12889/100000)⟩, ⟨11,6,false,(307367/500000)⟩, ⟨12,6,true,(147887/500000)⟩, ⟨13,8,true,(151253/500000)⟩, ⟨14,9,false,(6209/8000)⟩, ⟨15,8,false,(66563/125000)⟩, ⟨15,9,true,(135581/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12889/100000),(195363/500000)), ((124523/1000000),(432919/1000000)), ((589337/1000000),(52879/62500)), ((481531/1000000),(171843/200000)), ((589337/1000000),(52879/62500)), ((329857/500000),(87111/100000)), ((147887/500000),(307367/500000)), ((140953/1000000),(41591/100000)), ((151253/500000),(66563/125000)), ((135581/250000),(6209/8000)), ((102433/125000),1), ((63767/250000),(31657/55000)), ((125299/1000000),(394401/1000000)), ((204317/250000),1)]
def cutGroup6 : List Cut := [⟨24,7,true,(140953/1000000)⟩, ⟨16,7,false,(41591/100000)⟩, ⟨17,2,true,(589337/1000000)⟩, ⟨17,4,false,(52879/62500)⟩, ⟨18,0,true,(12889/100000)⟩, ⟨19,3,true,(481531/1000000)⟩, ⟨20,5,false,(87111/100000)⟩, ⟨21,12,true,(125299/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((129029/1000000),(194207/500000)), ((125323/1000000),(104659/250000)), ((589337/1000000),(52879/62500)), ((481531/1000000),(52879/62500)), ((589337/1000000),(52879/62500)), ((329857/500000),(87111/100000)), ((147887/500000),(307367/500000)), ((140953/1000000),(41591/100000)), ((151253/500000),(66563/125000)), ((135581/250000),(6209/8000)), ((102433/125000),1), ((127569/500000),(31657/55000)), ((125323/1000000),(394401/1000000)), ((204317/250000),1)]
def cutGroup7 : List Cut := [⟨22,1,true,(125299/1000000)⟩, ⟨23,3,false,(52879/62500)⟩, ⟨25,0,true,(129029/1000000)⟩, ⟨26,1,true,(125323/1000000)⟩, ⟨0,11,true,(127569/500000)⟩, ⟨2,0,false,(194207/500000)⟩, ⟨27,12,true,(125323/1000000)⟩, ⟨4,1,false,(104659/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((129029/1000000),(194207/500000)), ((125323/1000000),(104659/250000)), ((589337/1000000),(42131/50000)), ((481601/1000000),(52879/62500)), ((590137/1000000),(52879/62500)), ((134817/200000),(870967/1000000)), ((147887/500000),(307367/500000)), ((140953/1000000),(41591/100000)), ((151253/500000),(66563/125000)), ((135581/250000),(6209/8000)), ((102887/125000),1), ((127569/500000),(31657/55000)), ((125323/1000000),(61/160)), ((832281/1000000),1)]
def cutGroup8 : List Cut := [⟨6,5,true,(134817/200000)⟩, ⟨7,4,true,(590137/1000000)⟩, ⟨7,12,false,(61/160)⟩, ⟨8,2,false,(42131/50000)⟩, ⟨8,3,true,(481601/1000000)⟩, ⟨8,10,true,(102887/125000)⟩, ⟨9,5,false,(870967/1000000)⟩, ⟨9,13,true,(832281/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((129029/1000000),(194207/500000)), ((125323/1000000),(104659/250000)), ((589337/1000000),(42131/50000)), ((481601/1000000),(52879/62500)), ((590137/1000000),(52879/62500)), ((134817/200000),(870967/1000000)), ((148287/500000),(599477/1000000)), ((73801/500000),(12867/31250)), ((151653/500000),(516267/1000000)), ((34449/62500),(385207/500000)), ((102887/125000),1), ((127569/500000),(31657/55000)), ((125323/1000000),(61/160)), ((832281/1000000),1)]
def cutGroup9 : List Cut := [⟨11,6,false,(599477/1000000)⟩, ⟨12,6,true,(148287/500000)⟩, ⟨13,8,true,(151653/500000)⟩, ⟨14,9,false,(385207/500000)⟩, ⟨15,8,false,(516267/1000000)⟩, ⟨15,9,true,(34449/62500)⟩, ⟨24,7,true,(73801/500000)⟩, ⟨16,7,false,(12867/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,2,true,(590137/1000000)⟩, ⟨17,4,false,(42131/50000)⟩, ⟨18,0,true,(129653/1000000)⟩, ⟨19,3,true,(482043/1000000)⟩, ⟨20,5,false,(870347/1000000)⟩, ⟨21,12,true,(125557/1000000)⟩, ⟨22,1,true,(125557/1000000)⟩, ⟨23,3,false,(42131/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmppmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  exact coordinate_bounds p hbox hs hstate85


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-106932448087/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((35860784501/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-50417001361/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-205407223619/5500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((15589421541/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-19094866289/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-65184172757/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-54857950123/343750000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-73608118983/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-45943970181/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((82742323899/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-29752281429/343750000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-466597428357/5500000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((35217262983/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-19821347883/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨378, false, (2644723959751/5500000000000)⟩, ⟨359, false, (717063/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨134, false, (853984271401/1000000000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨237, false, (276217687041/500000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨37, false, (606853599171/1000000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6542278731/50000000000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (244061517099/1000000000000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4387234093/10000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (285671/1000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨29, true, (104498705517/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (9289559537/50000000000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,7,8) false (2644723959751/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((2644723959751/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (717063/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((717063/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (409863/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((409863/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (42131/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((42131/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2003318499/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2003318499/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (853984271401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((853984271401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (409863/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((409863/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9166708848731/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9166708848731/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (717063/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((717063/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (49228075153/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((49228075153/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (866865681061/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((866865681061/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (32524773153/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((32524773153/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (276217687041/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((276217687041/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (624093630861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((624093630861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (717063/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((717063/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (624093630861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((624093630861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (15603089457/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((15603089457/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (82610196877/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((82610196877/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (370347/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((370347/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (150184470413/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((150184470413/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (606853599171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((606853599171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (15603089457/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((15603089457/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (42131/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((42131/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (19278426493/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((19278426493/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (38760146673/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((38760146673/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (72320122877/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((72320122877/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3087355763697/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3087355763697/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6542278731/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6542278731/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (146015728599/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-146015728599/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (590137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-590137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (244061517099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-244061517099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (12806664249/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-12806664249/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7869/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7869/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4387234093/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4387234093/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (936734132223/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-936734132223/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (285671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-285671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (590137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-590137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (104498705517/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-104498705517/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (9289559537/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-9289559537/50000000000))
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (7,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (1,[124, 67]), (-1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 4 5 7 9
def clause : Clause := [[(1,[457, 269]), (-1,[579, 246]), (-1,[479, 256]), (-1,[459, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (1,[146, 79]), (-1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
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
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [56, 52, 39], ⟨245, true, (63369/200000)⟩⟩, ⟨.polynomial 1, [58, 53, 57, 54, 13], ⟨126, true, (161943/1000000)⟩⟩, ⟨.polynomial 2, [76, 47, 72, 50, 26], ⟨358, true, (128111/1000000)⟩⟩, ⟨.polynomial 3, [77, 46, 75, 47, 25], ⟨356, true, (175871/1000000)⟩⟩, ⟨.polynomial 4, [77, 1, 74, 48, 27], ⟨138, true, (237819/1000000)⟩⟩, ⟨.polynomial 5, [60, 39, 59, 40, 16], ⟨479, true, (52193/500000)⟩⟩, ⟨.polynomial 6, [53, 43, 51, 46, 12], ⟨148, true, (149367/1000000)⟩⟩, ⟨.polynomial 7, [86, 41, 71, 64, 26], ⟨129, true, (49407/500000)⟩⟩]
def state0 : List Endpoint := [⟨129, true, (49407/500000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨479, true, (52193/500000)⟩, ⟨138, true, (237819/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨358, true, (128111/1000000)⟩, ⟨126, true, (161943/1000000)⟩, ⟨245, true, (63369/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 38, 72, 52, 25], ⟨139, true, (129509/1000000)⟩⟩, ⟨.polynomial 9, [79, 46, 75, 54, 11], ⟨48, true, (140597/1000000)⟩⟩, ⟨.polynomial 10, [64, 40, 2, 46, 18], ⟨149, true, (12853/125000)⟩⟩, ⟨.polynomial 11, [39, 85, 52, 79, 2, 78, 27], ⟨137, true, (74407/500000)⟩⟩, ⟨.polynomial 12, [58, 76, 6, 85, 53, 81, 16], ⟨17, true, (97823/1000000)⟩⟩, ⟨.polynomial 13, [12, 75, 49, 90, 67, 80, 21], ⟨47, true, (143163/1000000)⟩⟩, ⟨.polynomial 14, [13, 78, 54, 89, 71, 79, 23], ⟨49, true, (30261/100000)⟩⟩, ⟨.polynomial 15, [88, 67, 58, 95, 87, 68, 30], ⟨16, true, (117181/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (117181/1000000)⟩, ⟨49, true, (30261/100000)⟩, ⟨47, true, (143163/1000000)⟩, ⟨17, true, (97823/1000000)⟩, ⟨137, true, (74407/500000)⟩, ⟨149, true, (12853/125000)⟩, ⟨48, true, (140597/1000000)⟩, ⟨139, true, (129509/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 95, 79, 73, 6, 14, 23], ⟨46, true, (115151/1000000)⟩⟩, ⟨.polynomial 17, [16, 60, 69, 64, 73, 61, 31], ⟨456, true, (21149/100000)⟩⟩, ⟨.polynomial 18, [74, 6, 68, 65, 73, 61, 32], ⟨467, true, (140087/1000000)⟩⟩, ⟨.polynomial 19, [71, 14, 68, 63, 70, 62, 33], ⟨568, true, (82477/500000)⟩⟩, ⟨.polynomial 20, [94, 55, 87, 67, 91, 60, 39], ⟨357, true, (38683/200000)⟩⟩, ⟨.polynomial 21, [81, 10, 62, 78, 79, 56, 26], ⟨279, true, (139553/1000000)⟩⟩, ⟨.polynomial 22, [103, 54, 79, 89, 101, 60, 41], ⟨257, true, (33461/250000)⟩⟩, ⟨.polynomial 23, [77, 86, 8, 72, 98, 56, 49], ⟨689, true, (44249/250000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (44249/250000)⟩, ⟨257, true, (33461/250000)⟩, ⟨279, true, (139553/1000000)⟩, ⟨357, true, (38683/200000)⟩, ⟨568, true, (82477/500000)⟩, ⟨467, true, (140087/1000000)⟩, ⟨456, true, (21149/100000)⟩, ⟨46, true, (115151/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [98, 52, 92, 65, 97, 53, 27], ⟨79, true, (126719/1000000)⟩⟩, ⟨.polynomial 25, [103, 8, 81], ⟨24, true, (301151/1000000)⟩⟩, ⟨.polynomial 26, [98, 10, 69], ⟨13, true, (303181/1000000)⟩⟩, ⟨.polynomial 27, [13, 14, 62], ⟨14, true, (166993/500000)⟩⟩, ⟨.polynomial 28, [95, 15, 60], ⟨15, true, (283823/1000000)⟩⟩, ⟨.polynomial 29, [96, 4, 58], ⟨59, true, (312719/1000000)⟩⟩, ⟨.polynomial 30, [91, 82, 26], ⟨235, true, (361871/1000000)⟩⟩, ⟨.polynomial 31, [92, 29, 74], ⟨123, true, (347943/1000000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (347943/1000000)⟩, ⟨235, true, (361871/1000000)⟩, ⟨59, true, (312719/1000000)⟩, ⟨15, true, (283823/1000000)⟩, ⟨14, true, (166993/500000)⟩, ⟨13, true, (303181/1000000)⟩, ⟨24, true, (301151/1000000)⟩, ⟨79, true, (126719/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 84, 14], ⟨245, true, (39749/100000)⟩⟩, ⟨.polynomial 33, [85, 82, 13], ⟨258, true, (175477/500000)⟩⟩, ⟨.polynomial 34, [11, 12, 63], ⟨259, true, (366397/1000000)⟩⟩, ⟨.polynomial 35, [14, 76, 64], ⟨359, true, (75883/200000)⟩⟩, ⟨.polynomial 36, [17, 30, 63], ⟨469, true, (337473/1000000)⟩⟩, ⟨.polynomial 37, [10, 58], ⟨17, true, (123331/1000000)⟩⟩, ⟨.polynomial 38, [7, 50], ⟨234, true, (131767/1000000)⟩⟩, ⟨.polynomial 39, [7, 52], ⟨127, true, (10003/62500)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (10003/62500)⟩, ⟨234, true, (131767/1000000)⟩, ⟨17, true, (123331/1000000)⟩, ⟨469, true, (337473/1000000)⟩, ⟨359, true, (75883/200000)⟩, ⟨259, true, (366397/1000000)⟩, ⟨258, true, (175477/500000)⟩, ⟨245, true, (39749/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [19, 40], ⟨578, true, (41/400)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 97, 24, 119, 111, 100, 86], ⟨368, true, (61449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 85, 26, 114, 32, 87, 35], ⟨468, true, (108491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 86, 27, 115, 109, 40, 74], ⟨568, true, (18251/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [64, 2, 107, 116, 15, 88, 75], ⟨156, true, (167039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [65, 3, 108, 117, 112, 24, 4], ⟨567, true, (111717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 81, 8, 32, 16, 82, 76], ⟨579, true, (120587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 79, 9, 114, 125, 99, 45], ⟨267, true, (103273/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (103273/1000000)⟩, ⟨579, true, (120587/1000000)⟩, ⟨567, true, (111717/1000000)⟩, ⟨156, true, (167039/500000)⟩, ⟨568, true, (18251/100000)⟩, ⟨468, true, (108491/1000000)⟩, ⟨368, true, (61449/500000)⟩, ⟨578, true, (41/400)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨267, true, (103273/1000000)⟩, ⟨579, true, (120587/1000000)⟩, ⟨567, true, (111717/1000000)⟩, ⟨156, true, (167039/500000)⟩, ⟨568, true, (18251/100000)⟩, ⟨468, true, (108491/1000000)⟩, ⟨368, true, (61449/500000)⟩, ⟨127, true, (10003/62500)⟩, ⟨234, true, (131767/1000000)⟩, ⟨469, true, (337473/1000000)⟩, ⟨359, true, (75883/200000)⟩, ⟨259, true, (366397/1000000)⟩, ⟨258, true, (175477/500000)⟩, ⟨245, true, (39749/100000)⟩, ⟨15, true, (283823/1000000)⟩, ⟨14, true, (166993/500000)⟩, ⟨13, true, (303181/1000000)⟩, ⟨24, true, (301151/1000000)⟩, ⟨79, true, (126719/1000000)⟩, ⟨689, true, (44249/250000)⟩, ⟨257, true, (33461/250000)⟩, ⟨279, true, (139553/1000000)⟩, ⟨357, true, (38683/200000)⟩, ⟨456, true, (21149/100000)⟩, ⟨46, true, (115151/1000000)⟩, ⟨47, true, (143163/1000000)⟩, ⟨137, true, (74407/500000)⟩, ⟨149, true, (12853/125000)⟩, ⟨139, true, (129509/1000000)⟩, ⟨129, true, (49407/500000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨358, true, (128111/1000000)⟩, ⟨126, true, (161943/1000000)⟩, ⟨359, false, (717063/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨134, false, (853984271401/1000000000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨237, false, (276217687041/500000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (244061517099/1000000000000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4387234093/10000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 36, 37, 39, 40, 41, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 78, 79, 80, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 104, 105, 107, 109, 111, 112, 114, 115, 119, 120, 122, 124, 125, 126, 127] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [49, 1, 18, 86, 17, 13, 78], ⟨247, true, (94813/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 2, 19, 87, 25, 24, 10], ⟨467, true, (167841/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [51, 3, 20, 88, 85, 6, 21], ⟨678, true, (123691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 34, 79, 85, 94, 90, 89], ⟨67, true, (117123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [51, 73, 37, 86, 16, 36, 65], ⟨568, true, (184051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 74, 38, 87, 26, 72, 64], ⟨679, true, (99937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [52, 74, 6, 88, 35, 34, 65], ⟨169, true, (100803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 30, 83, 86, 100, 22, 21], ⟨16, true, (77367/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (77367/500000)⟩, ⟨169, true, (100803/1000000)⟩, ⟨679, true, (99937/1000000)⟩, ⟨568, true, (184051/1000000)⟩, ⟨67, true, (117123/1000000)⟩, ⟨678, true, (123691/1000000)⟩, ⟨467, true, (167841/1000000)⟩, ⟨247, true, (94813/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [53, 31, 84, 87, 86, 19], ⟨269, true, (75801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [54, 32, 85, 88, 53, 75], ⟨146, false, (598123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [55, 33, 86, 89, 53, 74], ⟨469, false, (611113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 74, 18, 10, 55], ⟨127, false, (197307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 75, 19, 11, 90, 39], ⟨479, true, (119439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 76, 39, 85, 23, 77, 73], ⟨579, true, (12419/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 0, 81, 36, 30, 28, 98], ⟨17, true, (3083/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [49, 1, 82, 37, 84, 18, 8], ⟨167, true, (126371/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (126371/1000000)⟩, ⟨17, true, (3083/20000)⟩, ⟨579, true, (12419/100000)⟩, ⟨479, true, (119439/1000000)⟩, ⟨127, false, (197307/500000)⟩, ⟨469, false, (611113/1000000)⟩, ⟨146, false, (598123/1000000)⟩, ⟨269, true, (75801/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 0, 14, 79, 33, 109, 108], ⟨27, true, (136977/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 11, 4, 15, 97, 50, 46], ⟨127, true, (52121/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [7, 12, 5, 16, 96, 9], ⟨279, true, (143121/1000000)⟩⟩, ⟨.polynomial 41, [19, 3], ⟨124, true, (368247/500000)⟩⟩, ⟨.polynomial 42, [20, 14], ⟨249, true, (35503/50000)⟩⟩, ⟨.polynomial 43, [109, 13, 90], ⟨13, true, (170367/500000)⟩⟩, ⟨.polynomial 44, [110, 18, 90], ⟨37, true, (303123/1000000)⟩⟩, ⟨.polynomial 45, [111, 106, 29], ⟨38, true, (154449/500000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (154449/500000)⟩, ⟨37, true, (303123/1000000)⟩, ⟨13, true, (170367/500000)⟩, ⟨249, true, (35503/50000)⟩, ⟨124, true, (368247/500000)⟩, ⟨279, true, (143121/1000000)⟩, ⟨127, true, (52121/250000)⟩, ⟨27, true, (136977/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨38, true, (154449/500000)⟩, ⟨37, true, (303123/1000000)⟩, ⟨13, true, (170367/500000)⟩, ⟨249, true, (35503/50000)⟩, ⟨124, true, (368247/500000)⟩, ⟨279, true, (143121/1000000)⟩, ⟨127, true, (52121/250000)⟩, ⟨27, true, (136977/1000000)⟩, ⟨167, true, (126371/1000000)⟩, ⟨17, true, (3083/20000)⟩, ⟨579, true, (12419/100000)⟩, ⟨127, false, (197307/500000)⟩, ⟨469, false, (611113/1000000)⟩, ⟨146, false, (598123/1000000)⟩, ⟨16, true, (77367/500000)⟩, ⟨679, true, (99937/1000000)⟩, ⟨568, true, (184051/1000000)⟩, ⟨678, true, (123691/1000000)⟩, ⟨467, true, (167841/1000000)⟩, ⟨247, true, (94813/250000)⟩, ⟨267, true, (103273/1000000)⟩, ⟨567, true, (111717/1000000)⟩, ⟨468, true, (108491/1000000)⟩, ⟨234, true, (131767/1000000)⟩, ⟨245, true, (39749/100000)⟩, ⟨24, true, (301151/1000000)⟩, ⟨257, true, (33461/250000)⟩, ⟨47, true, (143163/1000000)⟩, ⟨149, true, (12853/125000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨359, false, (717063/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨237, false, (276217687041/500000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4387234093/10000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 26, 29, 32, 37, 41, 44, 49, 51, 54, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [27, 9, 59], ⟨14, true, (390313/1000000)⟩⟩, ⟨.polynomial 47, [80, 10, 59], ⟨15, true, (6803/20000)⟩⟩, ⟨.polynomial 48, [42, 8, 61], ⟨247, false, (282691/500000)⟩⟩, ⟨.polynomial 49, [74, 73, 19], ⟨258, true, (370051/1000000)⟩⟩, ⟨.polynomial 50, [30, 9, 14], ⟨259, true, (80231/200000)⟩⟩, ⟨.polynomial 51, [25, 75, 22], ⟨278, true, (79991/250000)⟩⟩, ⟨.polynomial 52, [65, 24, 14], ⟨146, true, (96803/250000)⟩⟩, ⟨.polynomial 53, [28, 17, 22], ⟨569, true, (83961/250000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (83961/250000)⟩, ⟨146, true, (96803/250000)⟩, ⟨278, true, (79991/250000)⟩, ⟨259, true, (80231/200000)⟩, ⟨258, true, (370051/1000000)⟩, ⟨247, false, (282691/500000)⟩, ⟨15, true, (6803/20000)⟩, ⟨14, true, (390313/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [33, 80, 92, 32, 48], ⟨25, true, (195057/1000000)⟩⟩, ⟨.polynomial 55, [82, 4, 12, 80, 50], ⟨269, true, (39717/250000)⟩⟩, ⟨.polynomial 56, [14, 30, 83, 16, 7], ⟨126, true, (84411/500000)⟩⟩, ⟨.polynomial 2, [92, 78, 11, 80, 63], ⟨358, true, (134213/1000000)⟩⟩, ⟨.polynomial 57, [35, 73, 36, 79, 47], ⟨248, true, (120091/1000000)⟩⟩, ⟨.polynomial 7, [97, 41, 90, 17, 61], ⟨129, true, (105383/1000000)⟩⟩, ⟨.polynomial 8, [16, 70, 91, 80, 60], ⟨139, true, (34677/250000)⟩⟩, ⟨.polynomial 58, [19, 71, 1, 77, 53], ⟨149, true, (1664/15625)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (1664/15625)⟩, ⟨139, true, (34677/250000)⟩, ⟨129, true, (105383/1000000)⟩, ⟨248, true, (120091/1000000)⟩, ⟨358, true, (134213/1000000)⟩, ⟨126, true, (84411/500000)⟩, ⟨269, true, (39717/250000)⟩, ⟨25, true, (195057/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [35, 71, 21, 75, 27], ⟨479, true, (123109/1000000)⟩⟩, ⟨.polynomial 9, [17, 78, 95, 84, 49], ⟨48, true, (147381/1000000)⟩⟩, ⟨.polynomial 60, [42, 27, 80, 25, 22, 97, 56], ⟨47, true, (38029/200000)⟩⟩, ⟨.polynomial 16, [41, 103, 95, 23, 1, 8, 55], ⟨46, true, (124157/1000000)⟩⟩, ⟨.polynomial 17, [44, 85, 91, 88, 93, 86, 63], ⟨456, true, (55877/250000)⟩⟩, ⟨.polynomial 61, [12, 80, 100, 25, 28, 83, 69], ⟨257, true, (71983/500000)⟩⟩, ⟨.polynomial 20, [103, 81, 101, 90, 23, 84, 70], ⟨357, true, (198171/1000000)⟩⟩, ⟨.polynomial 62, [1, 52, 17, 85, 19, 82, 63], ⟨578, true, (118401/1000000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (118401/1000000)⟩, ⟨357, true, (198171/1000000)⟩, ⟨257, true, (71983/500000)⟩, ⟨456, true, (55877/250000)⟩, ⟨46, true, (124157/1000000)⟩, ⟨47, true, (38029/200000)⟩, ⟨48, true, (147381/1000000)⟩, ⟨479, true, (123109/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [44, 8, 39, 28, 14, 83, 37], ⟨279, true, (83073/500000)⟩⟩, ⟨.polynomial 64, [49, 80, 85, 31, 20, 84, 64], ⟨157, true, (107111/1000000)⟩⟩, ⟨.polynomial 65, [30, 102, 25, 96, 110, 48, 80], ⟨168, true, (99283/500000)⟩⟩, ⟨.polynomial 24, [108, 82, 25, 90, 29, 37, 60], ⟨79, true, (30579/200000)⟩⟩, ⟨.polynomial 25, [111, 8, 101], ⟨24, true, (310157/1000000)⟩⟩, ⟨.polynomial 27, [10, 38, 88], ⟨14, true, (87459/200000)⟩⟩, ⟨.polynomial 28, [109, 39, 4], ⟨15, true, (354261/1000000)⟩⟩, ⟨.polynomial 29, [110, 3, 41], ⟨59, true, (74017/200000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (74017/200000)⟩, ⟨15, true, (354261/1000000)⟩, ⟨14, true, (87459/200000)⟩, ⟨24, true, (310157/1000000)⟩, ⟨79, true, (30579/200000)⟩, ⟨168, true, (99283/500000)⟩, ⟨157, true, (107111/1000000)⟩, ⟨279, true, (83073/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [105, 103, 11], ⟨245, true, (102377/250000)⟩⟩, ⟨.polynomial 66, [11, 39, 7], ⟨125, true, (459561/1000000)⟩⟩, ⟨.polynomial 34, [12, 9, 44], ⟨259, true, (217151/500000)⟩⟩, ⟨.polynomial 36, [53, 18, 50], ⟨469, true, (390887/1000000)⟩⟩, ⟨.polynomial 67, [5], ⟨13, true, (354261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 110, 17, 120, 37, 111, 104], ⟨368, true, (15963/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 103, 52, 118, 20, 105, 67], ⟨468, true, (54751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 104, 53, 119, 117, 27, 96], ⟨568, true, (93397/500000)⟩⟩]
def state13 : List Endpoint := [⟨568, true, (93397/500000)⟩, ⟨468, true, (54751/500000)⟩, ⟨368, true, (15963/125000)⟩, ⟨13, true, (354261/1000000)⟩, ⟨469, true, (390887/1000000)⟩, ⟨259, true, (217151/500000)⟩, ⟨125, true, (459561/1000000)⟩, ⟨245, true, (102377/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [89, 2, 116, 120, 119, 17, 16], ⟨567, true, (23047/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [89, 100, 50, 22, 9, 101, 97], ⟨579, true, (12779/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [88, 16, 51, 121, 13, 9, 46], ⟨247, true, (398223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [89, 17, 52, 122, 126, 114, 32], ⟨267, true, (52149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [90, 18, 53, 123, 120, 4, 17], ⟨678, true, (16487/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [90, 3, 17, 124, 25, 24, 9], ⟨467, true, (188243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [90, 76, 117, 121, 53, 47, 125], ⟨67, true, (65519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [90, 112, 36, 122, 43, 35, 104], ⟨568, true, (9559/50000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (9559/50000)⟩, ⟨67, true, (65519/500000)⟩, ⟨467, true, (188243/1000000)⟩, ⟨678, true, (16487/125000)⟩, ⟨267, true, (52149/500000)⟩, ⟨247, true, (398223/1000000)⟩, ⟨579, true, (12779/100000)⟩, ⟨567, true, (23047/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨568, true, (9559/50000)⟩, ⟨67, true, (65519/500000)⟩, ⟨467, true, (188243/1000000)⟩, ⟨678, true, (16487/125000)⟩, ⟨267, true, (52149/500000)⟩, ⟨247, true, (398223/1000000)⟩, ⟨567, true, (23047/200000)⟩, ⟨468, true, (54751/500000)⟩, ⟨368, true, (15963/125000)⟩, ⟨13, true, (354261/1000000)⟩, ⟨259, true, (217151/500000)⟩, ⟨125, true, (459561/1000000)⟩, ⟨245, true, (102377/250000)⟩, ⟨15, true, (354261/1000000)⟩, ⟨14, true, (87459/200000)⟩, ⟨24, true, (310157/1000000)⟩, ⟨79, true, (30579/200000)⟩, ⟨157, true, (107111/1000000)⟩, ⟨279, true, (83073/500000)⟩, ⟨357, true, (198171/1000000)⟩, ⟨257, true, (71983/500000)⟩, ⟨456, true, (55877/250000)⟩, ⟨47, true, (38029/200000)⟩, ⟨149, true, (1664/15625)⟩, ⟨139, true, (34677/250000)⟩, ⟨129, true, (105383/1000000)⟩, ⟨248, true, (120091/1000000)⟩, ⟨126, true, (84411/500000)⟩, ⟨569, true, (83961/250000)⟩, ⟨146, true, (96803/250000)⟩, ⟨249, true, (35503/50000)⟩, ⟨124, true, (368247/500000)⟩, ⟨127, true, (52121/250000)⟩, ⟨469, false, (611113/1000000)⟩, ⟨146, false, (598123/1000000)⟩, ⟨234, true, (131767/1000000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨359, false, (717063/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨237, false, (276217687041/500000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 32, 33, 34, 35, 37, 40, 41, 51, 52, 54, 60, 61, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 71, 27, 80, 18, 69, 62], ⟨679, true, (103899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [50, 71, 5, 81, 26, 25, 63], ⟨169, true, (51857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 23, 79, 80, 91, 16, 15], ⟨16, true, (7183/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 24, 80, 81, 34, 14], ⟨126, true, (170997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [51, 69, 36, 9, 51], ⟨127, false, (375643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [52, 70, 37, 10, 40, 79], ⟨347, true, (124731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [53, 71, 38, 11, 18, 74], ⟨457, true, (11101/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 72, 39, 12, 37, 30], ⟨479, true, (125099/1000000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (125099/1000000)⟩, ⟨457, true, (11101/100000)⟩, ⟨347, true, (124731/500000)⟩, ⟨127, false, (375643/1000000)⟩, ⟨126, true, (170997/1000000)⟩, ⟨16, true, (7183/40000)⟩, ⟨169, true, (51857/500000)⟩, ⟨679, true, (103899/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 73, 40, 13, 18, 74, 71], ⟨579, true, (25923/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 1, 78, 3, 80, 38, 7], ⟨167, true, (1631/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 1, 79, 29, 19, 23, 92], ⟨17, true, (174109/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [45, 1, 13, 76, 26, 100, 99], ⟨27, true, (35093/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [46, 2, 14, 77, 78, 75, 40], ⟨579, true, (65379/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [46, 12, 5, 15, 44, 9, 38], ⟨127, true, (226113/1000000)⟩⟩, ⟨.polynomial 41, [18, 4], ⟨124, true, (185407/250000)⟩⟩, ⟨.polynomial 42, [19, 14], ⟨249, true, (715047/1000000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (715047/1000000)⟩, ⟨124, true, (185407/250000)⟩, ⟨127, true, (226113/1000000)⟩, ⟨579, true, (65379/500000)⟩, ⟨27, true, (35093/250000)⟩, ⟨17, true, (174109/1000000)⟩, ⟨167, true, (1631/12500)⟩, ⟨579, true, (25923/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [101, 13, 87], ⟨13, true, (14623/40000)⟩⟩, ⟨.polynomial 44, [102, 18, 87], ⟨37, true, (158519/500000)⟩⟩, ⟨.polynomial 45, [103, 99, 26], ⟨38, true, (39213/125000)⟩⟩, ⟨.polynomial 46, [41, 8, 84], ⟨14, true, (228627/500000)⟩⟩, ⟨.polynomial 68, [42, 36, 12], ⟨49, true, (468139/1000000)⟩⟩, ⟨.polynomial 47, [105, 10, 38], ⟨15, true, (18711/50000)⟩⟩, ⟨.polynomial 69, [102, 18, 93], ⟨123, true, (356997/1000000)⟩⟩, ⟨.polynomial 70, [103, 27, 93], ⟨237, true, (145149/500000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (145149/500000)⟩, ⟨123, true, (356997/1000000)⟩, ⟨15, true, (18711/50000)⟩, ⟨49, true, (468139/1000000)⟩, ⟨14, true, (228627/500000)⟩, ⟨38, true, (39213/125000)⟩, ⟨37, true, (158519/500000)⟩, ⟨13, true, (14623/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [71, 10, 89], ⟨247, false, (547753/1000000)⟩⟩, ⟨.polynomial 71, [45, 11, 42], ⟨125, true, (47719/100000)⟩⟩, ⟨.polynomial 49, [103, 102, 26], ⟨258, true, (18859/50000)⟩⟩, ⟨.polynomial 50, [47, 45, 14], ⟨259, true, (44087/100000)⟩⟩, ⟨.polynomial 51, [32, 104, 31], ⟨278, true, (164597/500000)⟩⟩, ⟨.polynomial 52, [94, 31, 19], ⟨146, true, (411723/1000000)⟩⟩, ⟨.polynomial 53, [36, 17, 29], ⟨569, true, (87473/250000)⟩⟩, ⟨.polynomial 54, [46, 5, 120, 43, 78], ⟨25, true, (214667/1000000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (214667/1000000)⟩, ⟨569, true, (87473/250000)⟩, ⟨146, true, (411723/1000000)⟩, ⟨278, true, (164597/500000)⟩, ⟨259, true, (44087/100000)⟩, ⟨258, true, (18859/50000)⟩, ⟨125, true, (47719/100000)⟩, ⟨247, false, (547753/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨25, true, (214667/1000000)⟩, ⟨569, true, (87473/250000)⟩, ⟨146, true, (411723/1000000)⟩, ⟨278, true, (164597/500000)⟩, ⟨259, true, (44087/100000)⟩, ⟨258, true, (18859/50000)⟩, ⟨247, false, (547753/1000000)⟩, ⟨237, true, (145149/500000)⟩, ⟨123, true, (356997/1000000)⟩, ⟨15, true, (18711/50000)⟩, ⟨49, true, (468139/1000000)⟩, ⟨14, true, (228627/500000)⟩, ⟨38, true, (39213/125000)⟩, ⟨37, true, (158519/500000)⟩, ⟨13, true, (14623/40000)⟩, ⟨249, true, (715047/1000000)⟩, ⟨124, true, (185407/250000)⟩, ⟨127, true, (226113/1000000)⟩, ⟨579, true, (65379/500000)⟩, ⟨27, true, (35093/250000)⟩, ⟨17, true, (174109/1000000)⟩, ⟨457, true, (11101/100000)⟩, ⟨127, false, (375643/1000000)⟩, ⟨16, true, (7183/40000)⟩, ⟨679, true, (103899/1000000)⟩, ⟨467, true, (188243/1000000)⟩, ⟨267, true, (52149/500000)⟩, ⟨247, true, (398223/1000000)⟩, ⟨468, true, (54751/500000)⟩, ⟨245, true, (102377/250000)⟩, ⟨24, true, (310157/1000000)⟩, ⟨157, true, (107111/1000000)⟩, ⟨279, true, (83073/500000)⟩, ⟨149, true, (1664/15625)⟩, ⟨129, true, (105383/1000000)⟩, ⟨248, true, (120091/1000000)⟩, ⟨146, false, (598123/1000000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 29, 31, 34, 36, 37, 39, 44, 47, 49, 50, 55, 57, 58, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 72, [30, 34, 88, 15, 47], ⟨29, true, (114417/1000000)⟩⟩, ⟨.polynomial 73, [9, 36, 79, 17, 44], ⟨234, true, (134211/1000000)⟩⟩, ⟨.polynomial 55, [79, 6, 17, 78, 50], ⟨269, true, (165259/1000000)⟩⟩, ⟨.polynomial 56, [19, 29, 80, 20, 9], ⟨126, true, (44901/250000)⟩⟩, ⟨.polynomial 2, [89, 76, 16, 78, 62], ⟨358, true, (67597/500000)⟩⟩, ⟨.polynomial 57, [3, 71, 34, 77, 47], ⟨248, true, (30843/250000)⟩⟩, ⟨.polynomial 7, [94, 39, 87, 22, 60], ⟨129, true, (13311/125000)⟩⟩, ⟨.polynomial 8, [21, 69, 88, 78, 59], ⟨139, true, (142409/1000000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (142409/1000000)⟩, ⟨129, true, (13311/125000)⟩, ⟨248, true, (30843/250000)⟩, ⟨358, true, (67597/500000)⟩, ⟨126, true, (44901/250000)⟩, ⟨269, true, (165259/1000000)⟩, ⟨234, true, (134211/1000000)⟩, ⟨29, true, (114417/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [24, 70, 1, 75, 53], ⟨149, true, (107307/1000000)⟩⟩, ⟨.polynomial 59, [36, 70, 41, 73, 31], ⟨479, true, (139723/1000000)⟩⟩, ⟨.polynomial 9, [22, 76, 92, 82, 49], ⟨48, true, (148471/1000000)⟩⟩, ⟨.polynomial 11, [72, 96, 79, 20, 3, 94, 62], ⟨137, true, (6597/40000)⟩⟩, ⟨.polynomial 60, [41, 32, 79, 31, 28, 95, 57], ⟨47, true, (204109/1000000)⟩⟩, ⟨.polynomial 16, [41, 101, 93, 29, 2, 9, 56], ⟨46, true, (15873/125000)⟩⟩, ⟨.polynomial 17, [43, 84, 90, 87, 91, 85, 63], ⟨456, true, (225299/1000000)⟩⟩, ⟨.polynomial 61, [15, 79, 98, 31, 34, 82, 69], ⟨257, true, (73871/500000)⟩⟩]
def state20 : List Endpoint := [⟨257, true, (73871/500000)⟩, ⟨456, true, (225299/1000000)⟩, ⟨46, true, (15873/125000)⟩, ⟨47, true, (204109/1000000)⟩, ⟨137, true, (6597/40000)⟩, ⟨48, true, (148471/1000000)⟩, ⟨479, true, (139723/1000000)⟩, ⟨149, true, (107307/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [101, 80, 99, 89, 29, 83, 70], ⟨357, true, (100457/500000)⟩⟩, ⟨.polynomial 62, [1, 54, 20, 84, 22, 81, 64], ⟨578, true, (121371/1000000)⟩⟩, ⟨.polynomial 63, [44, 9, 42, 34, 15, 82, 54], ⟨279, true, (86617/500000)⟩⟩, ⟨.polynomial 74, [49, 20, 29, 95, 18, 4, 65], ⟨56, true, (203371/1000000)⟩⟩, ⟨.polynomial 22, [50, 51, 36, 103, 108, 41, 74], ⟨257, true, (75953/500000)⟩⟩, ⟨.polynomial 64, [50, 82, 86, 38, 25, 85, 67], ⟨157, true, (14311/125000)⟩⟩, ⟨.polynomial 65, [38, 102, 33, 97, 110, 50, 82], ⟨168, true, (105157/500000)⟩⟩, ⟨.polynomial 24, [108, 84, 32, 91, 37, 41, 63], ⟨79, true, (81583/500000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (81583/500000)⟩, ⟨168, true, (105157/500000)⟩, ⟨157, true, (14311/125000)⟩, ⟨257, true, (75953/500000)⟩, ⟨56, true, (203371/1000000)⟩, ⟨279, true, (86617/500000)⟩, ⟨578, true, (121371/1000000)⟩, ⟨357, true, (100457/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [111, 10, 101], ⟨24, true, (39123/125000)⟩⟩, ⟨.polynomial 27, [12, 45, 89], ⟨14, true, (235609/500000)⟩⟩, ⟨.polynomial 75, [13, 2, 16], ⟨49, true, (253499/500000)⟩⟩, ⟨.polynomial 28, [110, 47, 5], ⟨15, true, (381597/1000000)⟩⟩, ⟨.polynomial 32, [105, 104, 13], ⟨245, true, (411299/1000000)⟩⟩, ⟨.polynomial 76, [56, 75, 10], ⟨479, false, (151493/500000)⟩⟩, ⟨.polynomial 77, [26, 105, 7], ⟨128, true, (241459/500000)⟩⟩, ⟨.polynomial 36, [56, 21, 55], ⟨469, true, (86373/200000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (86373/200000)⟩, ⟨128, true, (241459/500000)⟩, ⟨479, false, (151493/500000)⟩, ⟨245, true, (411299/1000000)⟩, ⟨15, true, (381597/1000000)⟩, ⟨49, true, (253499/500000)⟩, ⟨14, true, (235609/500000)⟩, ⟨24, true, (39123/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 78, [39, 38], ⟨234, true, (134861/1000000)⟩⟩, ⟨.polynomial 67, [5], ⟨13, true, (381597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [94, 111, 20, 121, 46, 112, 106], ⟨368, true, (32119/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 73, 15, 119, 116, 27, 97], ⟨169, true, (4197/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 106, 59, 120, 25, 108, 73], ⟨468, true, (3427/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [92, 2, 117, 121, 120, 20, 19], ⟨567, true, (7263/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [90, 16, 58, 121, 13, 9, 54], ⟨247, true, (202141/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 17, 59, 122, 126, 115, 35], ⟨267, true, (6619/62500)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (6619/62500)⟩, ⟨247, true, (202141/500000)⟩, ⟨567, true, (7263/62500)⟩, ⟨468, true, (3427/31250)⟩, ⟨169, true, (4197/40000)⟩, ⟨368, true, (32119/250000)⟩, ⟨13, true, (381597/1000000)⟩, ⟨234, true, (134861/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨267, true, (6619/62500)⟩, ⟨247, true, (202141/500000)⟩, ⟨567, true, (7263/62500)⟩, ⟨468, true, (3427/31250)⟩, ⟨169, true, (4197/40000)⟩, ⟨368, true, (32119/250000)⟩, ⟨13, true, (381597/1000000)⟩, ⟨234, true, (134861/1000000)⟩, ⟨469, true, (86373/200000)⟩, ⟨128, true, (241459/500000)⟩, ⟨479, false, (151493/500000)⟩, ⟨245, true, (411299/1000000)⟩, ⟨15, true, (381597/1000000)⟩, ⟨49, true, (253499/500000)⟩, ⟨14, true, (235609/500000)⟩, ⟨24, true, (39123/125000)⟩, ⟨79, true, (81583/500000)⟩, ⟨157, true, (14311/125000)⟩, ⟨257, true, (75953/500000)⟩, ⟨279, true, (86617/500000)⟩, ⟨456, true, (225299/1000000)⟩, ⟨46, true, (15873/125000)⟩, ⟨47, true, (204109/1000000)⟩, ⟨137, true, (6597/40000)⟩, ⟨479, true, (139723/1000000)⟩, ⟨149, true, (107307/1000000)⟩, ⟨129, true, (13311/125000)⟩, ⟨248, true, (30843/250000)⟩, ⟨358, true, (67597/500000)⟩, ⟨126, true, (44901/250000)⟩, ⟨569, true, (87473/250000)⟩, ⟨146, true, (411723/1000000)⟩, ⟨258, true, (18859/50000)⟩, ⟨247, false, (547753/1000000)⟩, ⟨37, true, (158519/500000)⟩, ⟨124, true, (185407/250000)⟩, ⟨127, true, (226113/1000000)⟩, ⟨579, true, (65379/500000)⟩, ⟨27, true, (35093/250000)⟩, ⟨17, true, (174109/1000000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 41, 42, 45, 46, 53, 56, 57, 58, 59, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [55, 17, 39, 86, 89, 32, 9], ⟨278, true, (168387/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 38, 17, 87, 22, 21, 9], ⟨467, true, (4953/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [55, 43, 81, 84, 40, 36, 88], ⟨67, true, (5347/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 76, 32, 85, 35, 31, 69], ⟨568, true, (192931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 77, 33, 86, 23, 75, 68], ⟨679, true, (26239/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 25, 84, 85, 96, 19, 17], ⟨16, true, (188333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [56, 73, 42, 7, 68, 63], ⟨17, false, (174529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [57, 74, 43, 8, 57], ⟨127, false, (23099/62500)⟩⟩]
def state24 : List Endpoint := [⟨127, false, (23099/62500)⟩, ⟨17, false, (174529/500000)⟩, ⟨16, true, (188333/1000000)⟩, ⟨679, true, (26239/250000)⟩, ⟨568, true, (192931/1000000)⟩, ⟨67, true, (5347/40000)⟩, ⟨467, true, (4953/25000)⟩, ⟨278, true, (168387/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 75, 44, 9, 15, 84], ⟨347, true, (2027/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [59, 76, 45, 10, 20, 79], ⟨457, true, (112223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [60, 77, 46, 11, 60], ⟨147, false, (236471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [44, 9, 11, 91, 46, 47], ⟨126, true, (90889/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [45, 10, 12, 92, 62, 1], ⟨146, false, (592233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [46, 11, 13, 93, 62, 23], ⟨469, false, (19011/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 38, 85, 5, 20, 28, 98], ⟨17, true, (11701/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 39, 86, 6, 88, 46, 19], ⟨167, true, (418/3125)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (418/3125)⟩, ⟨17, true, (11701/62500)⟩, ⟨469, false, (19011/31250)⟩, ⟨146, false, (592233/1000000)⟩, ⟨126, true, (90889/500000)⟩, ⟨147, false, (236471/1000000)⟩, ⟨457, true, (112223/1000000)⟩, ⟨347, true, (2027/8000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 0, 14, 83, 31, 107, 106], ⟨27, true, (35671/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 1, 15, 84, 85, 82, 47], ⟨579, true, (6667/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 42, 16, 53, 6, 44], ⟨127, true, (233357/1000000)⟩⟩, ⟨.polynomial 41, [19, 3], ⟨124, true, (373257/500000)⟩⟩, ⟨.polynomial 42, [20, 15], ⟨249, true, (71771/100000)⟩⟩, ⟨.polynomial 44, [108, 18, 93], ⟨37, true, (12787/40000)⟩⟩, ⟨.polynomial 45, [109, 105, 27], ⟨38, true, (78619/250000)⟩⟩, ⟨.polynomial 46, [45, 8, 90], ⟨14, true, (19373/40000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (19373/40000)⟩, ⟨38, true, (78619/250000)⟩, ⟨37, true, (12787/40000)⟩, ⟨249, true, (71771/100000)⟩, ⟨124, true, (373257/500000)⟩, ⟨127, true, (233357/1000000)⟩, ⟨579, true, (6667/50000)⟩, ⟨27, true, (35671/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [110, 9, 41], ⟨15, true, (24669/62500)⟩⟩, ⟨.polynomial 69, [107, 13, 98], ⟨123, true, (183889/500000)⟩⟩, ⟨.polynomial 70, [108, 26, 98], ⟨237, true, (4561/15625)⟩⟩, ⟨.polynomial 79, [77, 107, 15], ⟨146, false, (74011/125000)⟩⟩, ⟨.polynomial 48, [78, 9, 95], ⟨247, false, (540509/1000000)⟩⟩, ⟨.polynomial 49, [108, 107, 25], ⟨258, true, (378931/1000000)⟩⟩, ⟨.polynomial 50, [48, 49, 12], ⟨259, true, (5731/12500)⟩⟩, ⟨.polynomial 52, [98, 29, 15], ⟨146, true, (5311/12500)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (5311/12500)⟩, ⟨259, true, (5731/12500)⟩, ⟨258, true, (378931/1000000)⟩, ⟨247, false, (540509/1000000)⟩, ⟨146, false, (74011/125000)⟩, ⟨237, true, (4561/15625)⟩, ⟨123, true, (183889/500000)⟩, ⟨15, true, (24669/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, true, (5311/12500)⟩, ⟨259, true, (5731/12500)⟩, ⟨258, true, (378931/1000000)⟩, ⟨247, false, (540509/1000000)⟩, ⟨146, false, (74011/125000)⟩, ⟨237, true, (4561/15625)⟩, ⟨123, true, (183889/500000)⟩, ⟨15, true, (24669/62500)⟩, ⟨14, true, (19373/40000)⟩, ⟨38, true, (78619/250000)⟩, ⟨37, true, (12787/40000)⟩, ⟨249, true, (71771/100000)⟩, ⟨124, true, (373257/500000)⟩, ⟨127, true, (233357/1000000)⟩, ⟨579, true, (6667/50000)⟩, ⟨27, true, (35671/250000)⟩, ⟨17, true, (11701/62500)⟩, ⟨457, true, (112223/1000000)⟩, ⟨127, false, (23099/62500)⟩, ⟨17, false, (174529/500000)⟩, ⟨16, true, (188333/1000000)⟩, ⟨679, true, (26239/250000)⟩, ⟨467, true, (4953/25000)⟩, ⟨278, true, (168387/500000)⟩, ⟨267, true, (6619/62500)⟩, ⟨247, true, (202141/500000)⟩, ⟨567, true, (7263/62500)⟩, ⟨468, true, (3427/31250)⟩, ⟨368, true, (32119/250000)⟩, ⟨13, true, (381597/1000000)⟩, ⟨245, true, (411299/1000000)⟩, ⟨49, true, (253499/500000)⟩, ⟨24, true, (39123/125000)⟩, ⟨157, true, (14311/125000)⟩, ⟨257, true, (75953/500000)⟩, ⟨279, true, (86617/500000)⟩, ⟨137, true, (6597/40000)⟩, ⟨149, true, (107307/1000000)⟩, ⟨129, true, (13311/125000)⟩, ⟨248, true, (30843/250000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨358, false, (409863/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12806664249/25000000000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (936734132223/2750000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 22, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 37, 38, 43, 45, 47, 49, 50, 51, 55, 57, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [26, 14, 21], ⟨569, true, (44313/125000)⟩⟩, ⟨.polynomial 72, [33, 39, 92, 12, 51], ⟨29, true, (23089/200000)⟩⟩, ⟨.polynomial 73, [8, 41, 83, 14, 48], ⟨234, true, (68879/500000)⟩⟩, ⟨.polynomial 56, [15, 27, 83, 16, 6], ⟨126, true, (93209/500000)⟩⟩, ⟨.polynomial 80, [84, 39, 15, 28, 7], ⟨269, true, (17043/100000)⟩⟩, ⟨.polynomial 2, [93, 80, 14, 82, 66], ⟨358, true, (16919/125000)⟩⟩, ⟨.polynomial 57, [3, 75, 36, 81, 51], ⟨248, true, (124583/1000000)⟩⟩, ⟨.polynomial 7, [98, 44, 91, 19, 64], ⟨129, true, (107203/1000000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (107203/1000000)⟩, ⟨248, true, (124583/1000000)⟩, ⟨358, true, (16919/125000)⟩, ⟨269, true, (17043/100000)⟩, ⟨126, true, (93209/500000)⟩, ⟨234, true, (68879/500000)⟩, ⟨29, true, (23089/200000)⟩, ⟨569, true, (44313/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [37, 72, 92, 44, 27], ⟨139, true, (14561/100000)⟩⟩, ⟨.polynomial 58, [21, 74, 1, 79, 57], ⟨149, true, (6751/62500)⟩⟩, ⟨.polynomial 82, [15, 77, 35, 46, 28], ⟨347, true, (253861/1000000)⟩⟩, ⟨.polynomial 59, [36, 75, 46, 78, 29], ⟨479, true, (72661/500000)⟩⟩, ⟨.polynomial 9, [21, 81, 97, 87, 54], ⟨48, true, (148647/1000000)⟩⟩, ⟨.polynomial 11, [77, 101, 84, 20, 4, 99, 67], ⟨137, true, (33691/200000)⟩⟩, ⟨.polynomial 60, [44, 30, 84, 29, 26, 100, 62], ⟨47, true, (42471/200000)⟩⟩, ⟨.polynomial 16, [42, 106, 98, 27, 2, 11, 61], ⟨46, true, (128801/1000000)⟩⟩]
def state29 : List Endpoint := [⟨46, true, (128801/1000000)⟩, ⟨47, true, (42471/200000)⟩, ⟨137, true, (33691/200000)⟩, ⟨48, true, (148647/1000000)⟩, ⟨479, true, (72661/500000)⟩, ⟨347, true, (253861/1000000)⟩, ⟨149, true, (6751/62500)⟩, ⟨139, true, (14561/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 17, [46, 89, 95, 92, 96, 90, 68], ⟨456, true, (112783/500000)⟩⟩, ⟨.polynomial 83, [29, 45, 57, 99, 10, 90, 63], ⟨346, true, (145663/1000000)⟩⟩, ⟨.polynomial 20, [106, 85, 104, 94, 28, 88, 75], ⟨357, true, (100717/500000)⟩⟩, ⟨.polynomial 62, [53, 59, 42, 89, 21, 86, 69], ⟨578, true, (123553/1000000)⟩⟩, ⟨.polynomial 63, [44, 10, 41, 32, 15, 87, 24], ⟨279, true, (8921/50000)⟩⟩, ⟨.polynomial 74, [53, 20, 52, 100, 19, 4, 70], ⟨56, true, (42117/200000)⟩⟩, ⟨.polynomial 22, [54, 55, 34, 108, 113, 39, 79], ⟨257, true, (78099/500000)⟩⟩, ⟨.polynomial 64, [53, 87, 91, 36, 24, 90, 72], ⟨157, true, (58661/500000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (58661/500000)⟩, ⟨257, true, (78099/500000)⟩, ⟨56, true, (42117/200000)⟩, ⟨279, true, (8921/50000)⟩, ⟨578, true, (123553/1000000)⟩, ⟨357, true, (100717/500000)⟩, ⟨346, true, (145663/1000000)⟩, ⟨456, true, (112783/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [36, 107, 32, 102, 115, 51, 87], ⟨168, true, (215477/1000000)⟩⟩, ⟨.polynomial 24, [113, 89, 32, 96, 54, 39, 68], ⟨79, true, (84541/500000)⟩⟩, ⟨.polynomial 25, [116, 10, 106], ⟨24, true, (314801/1000000)⟩⟩, ⟨.polynomial 84, [114, 11, 9], ⟨34, true, (45933/125000)⟩⟩, ⟨.polynomial 27, [13, 44, 95], ⟨14, true, (492571/1000000)⟩⟩, ⟨.polynomial 75, [14, 3, 17], ⟨49, true, (526759/1000000)⟩⟩, ⟨.polynomial 28, [116, 46, 6], ⟨15, true, (198769/500000)⟩⟩, ⟨.polynomial 32, [111, 110, 14], ⟨245, true, (205783/500000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (205783/500000)⟩, ⟨15, true, (198769/500000)⟩, ⟨49, true, (526759/1000000)⟩, ⟨14, true, (492571/1000000)⟩, ⟨34, true, (45933/125000)⟩, ⟨24, true, (314801/1000000)⟩, ⟨79, true, (84541/500000)⟩, ⟨168, true, (215477/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨245, true, (205783/500000)⟩, ⟨15, true, (198769/500000)⟩, ⟨49, true, (526759/1000000)⟩, ⟨14, true, (492571/1000000)⟩, ⟨34, true, (45933/125000)⟩, ⟨24, true, (314801/1000000)⟩, ⟨79, true, (84541/500000)⟩, ⟨168, true, (215477/1000000)⟩, ⟨157, true, (58661/500000)⟩, ⟨257, true, (78099/500000)⟩, ⟨56, true, (42117/200000)⟩, ⟨279, true, (8921/50000)⟩, ⟨578, true, (123553/1000000)⟩, ⟨357, true, (100717/500000)⟩, ⟨456, true, (112783/500000)⟩, ⟨46, true, (128801/1000000)⟩, ⟨47, true, (42471/200000)⟩, ⟨137, true, (33691/200000)⟩, ⟨48, true, (148647/1000000)⟩, ⟨479, true, (72661/500000)⟩, ⟨347, true, (253861/1000000)⟩, ⟨149, true, (6751/62500)⟩, ⟨139, true, (14561/100000)⟩, ⟨129, true, (107203/1000000)⟩, ⟨248, true, (124583/1000000)⟩, ⟨358, true, (16919/125000)⟩, ⟨126, true, (93209/500000)⟩, ⟨234, true, (68879/500000)⟩, ⟨569, true, (44313/125000)⟩, ⟨146, true, (5311/12500)⟩, ⟨258, true, (378931/1000000)⟩, ⟨247, false, (540509/1000000)⟩, ⟨38, true, (78619/250000)⟩, ⟨37, true, (12787/40000)⟩, ⟨124, true, (373257/500000)⟩, ⟨127, true, (233357/1000000)⟩, ⟨579, true, (6667/50000)⟩, ⟨27, true, (35671/250000)⟩, ⟨17, true, (11701/62500)⟩, ⟨16, true, (188333/1000000)⟩, ⟨679, true, (26239/250000)⟩, ⟨467, true, (4953/25000)⟩, ⟨247, true, (202141/500000)⟩, ⟨148, true, (149367/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 41, 42, 44, 45, 46, 47, 48, 52, 53, 54, 57, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 76, [42, 51, 11], ⟨479, false, (291741/1000000)⟩⟩, ⟨.polynomial 77, [27, 80, 8], ⟨128, true, (98979/200000)⟩⟩, ⟨.polynomial 85, [22, 19, 71], ⟨134, true, (128829/250000)⟩⟩, ⟨.polynomial 36, [44, 22, 43], ⟨469, true, (224199/500000)⟩⟩, ⟨.polynomial 67, [5], ⟨13, true, (198769/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 86, 20, 95, 37, 87, 82], ⟨368, true, (643/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 50, 16, 93, 91, 28, 73], ⟨169, true, (26537/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 82, 46, 94, 25, 84, 50], ⟨468, true, (109691/1000000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (109691/1000000)⟩, ⟨169, true, (26537/250000)⟩, ⟨368, true, (643/5000)⟩, ⟨13, true, (198769/500000)⟩, ⟨469, true, (224199/500000)⟩, ⟨134, true, (128829/250000)⟩, ⟨128, true, (98979/200000)⟩, ⟨479, false, (291741/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [68, 2, 92, 95, 94, 21, 20], ⟨567, true, (29167/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 17, 47, 95, 14, 9, 43], ⟨247, true, (102039/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 18, 48, 96, 100, 90, 36], ⟨267, true, (2673/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [68, 19, 49, 97, 100, 41, 9], ⟨278, true, (170573/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [68, 48, 18, 98, 27, 26, 8], ⟨467, true, (101321/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [68, 57, 93, 96, 50, 46, 99], ⟨67, true, (16823/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 89, 40, 97, 44, 39, 82], ⟨568, true, (193303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 90, 41, 98, 26, 88, 81], ⟨679, true, (1652/15625)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (1652/15625)⟩, ⟨568, true, (193303/1000000)⟩, ⟨67, true, (16823/125000)⟩, ⟨467, true, (101321/500000)⟩, ⟨278, true, (170573/500000)⟩, ⟨267, true, (2673/25000)⟩, ⟨247, true, (102039/250000)⟩, ⟨567, true, (29167/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 30, 96, 97, 107, 19, 17], ⟨16, true, (38733/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [69, 86, 52, 7, 81, 76], ⟨17, false, (86437/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 87, 53, 8, 70], ⟨127, false, (36571/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 88, 54, 9, 46, 16], ⟨347, true, (257411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [72, 89, 55, 10, 20, 92], ⟨457, true, (14113/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [73, 90, 56, 11, 73], ⟨147, false, (225353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [53, 9, 11, 103, 56, 57], ⟨126, true, (187821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [54, 10, 12, 104, 75, 1], ⟨146, false, (58501/100000)⟩⟩]
def state34 : List Endpoint := [⟨146, false, (58501/100000)⟩, ⟨126, true, (187821/1000000)⟩, ⟨147, false, (225353/1000000)⟩, ⟨457, true, (14113/125000)⟩, ⟨347, true, (257411/1000000)⟩, ⟨127, false, (36571/100000)⟩, ⟨17, false, (86437/250000)⟩, ⟨16, true, (38733/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [55, 11, 13, 105, 75, 23], ⟨469, false, (601207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [71, 44, 98, 5, 20, 28, 110], ⟨17, true, (194601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 45, 99, 6, 101, 55, 19], ⟨167, true, (6787/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 0, 14, 96, 32, 118, 117], ⟨27, true, (9029/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 1, 15, 97, 98, 95, 56], ⟨579, true, (134571/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 13, 48, 16, 63, 6, 52], ⟨127, true, (119559/500000)⟩⟩, ⟨.polynomial 41, [19, 3], ⟨124, true, (74951/100000)⟩⟩, ⟨.polynomial 44, [118, 17, 105], ⟨37, true, (40073/125000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (40073/125000)⟩, ⟨124, true, (74951/100000)⟩, ⟨127, true, (119559/500000)⟩, ⟨579, true, (134571/1000000)⟩, ⟨27, true, (9029/62500)⟩, ⟨167, true, (6787/50000)⟩, ⟨17, true, (194601/1000000)⟩, ⟨469, false, (601207/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (40073/125000)⟩, ⟨124, true, (74951/100000)⟩, ⟨127, true, (119559/500000)⟩, ⟨579, true, (134571/1000000)⟩, ⟨27, true, (9029/62500)⟩, ⟨167, true, (6787/50000)⟩, ⟨17, true, (194601/1000000)⟩, ⟨146, false, (58501/100000)⟩, ⟨126, true, (187821/1000000)⟩, ⟨457, true, (14113/125000)⟩, ⟨347, true, (257411/1000000)⟩, ⟨127, false, (36571/100000)⟩, ⟨17, false, (86437/250000)⟩, ⟨16, true, (38733/200000)⟩, ⟨679, true, (1652/15625)⟩, ⟨568, true, (193303/1000000)⟩, ⟨467, true, (101321/500000)⟩, ⟨278, true, (170573/500000)⟩, ⟨267, true, (2673/25000)⟩, ⟨247, true, (102039/250000)⟩, ⟨567, true, (29167/250000)⟩, ⟨468, true, (109691/1000000)⟩, ⟨368, true, (643/5000)⟩, ⟨13, true, (198769/500000)⟩, ⟨245, true, (205783/500000)⟩, ⟨49, true, (526759/1000000)⟩, ⟨34, true, (45933/125000)⟩, ⟨24, true, (314801/1000000)⟩, ⟨157, true, (58661/500000)⟩, ⟨257, true, (78099/500000)⟩, ⟨279, true, (8921/50000)⟩, ⟨47, true, (42471/200000)⟩, ⟨137, true, (33691/200000)⟩, ⟨479, true, (72661/500000)⟩, ⟨149, true, (6751/62500)⟩, ⟨129, true, (107203/1000000)⟩, ⟨248, true, (124583/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 32, 34, 36, 37, 40, 41, 43, 48, 49, 51, 53, 55, 56, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [80, 77, 22], ⟨38, true, (1573/5000)⟩⟩, ⟨.polynomial 46, [32, 7, 63], ⟨14, true, (124989/250000)⟩⟩, ⟨.polynomial 47, [81, 8, 30], ⟨15, true, (404923/1000000)⟩⟩, ⟨.polynomial 69, [79, 11, 71], ⟨123, true, (373821/1000000)⟩⟩, ⟨.polynomial 70, [80, 22, 71], ⟨237, true, (7323/25000)⟩⟩, ⟨.polynomial 48, [50, 7, 67], ⟨247, false, (133687/250000)⟩⟩, ⟨.polynomial 86, [25, 36, 39], ⟨249, true, (365949/500000)⟩⟩, ⟨.polynomial 49, [80, 79, 22], ⟨258, true, (379303/1000000)⟩⟩]
def state36 : List Endpoint := [⟨258, true, (379303/1000000)⟩, ⟨249, true, (365949/500000)⟩, ⟨247, false, (133687/250000)⟩, ⟨237, true, (7323/25000)⟩, ⟨123, true, (373821/1000000)⟩, ⟨15, true, (404923/1000000)⟩, ⟨14, true, (124989/250000)⟩, ⟨38, true, (1573/5000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [37, 38, 11], ⟨259, true, (469189/1000000)⟩⟩, ⟨.polynomial 87, [19, 41, 71], ⟨134, true, (259433/500000)⟩⟩, ⟨.polynomial 52, [72, 26, 15], ⟨146, true, (215691/500000)⟩⟩, ⟨.polynomial 53, [31, 14, 25], ⟨569, true, (356967/1000000)⟩⟩, ⟨.polynomial 72, [39, 47, 96, 5, 57], ⟨29, true, (2349/20000)⟩⟩, ⟨.polynomial 73, [9, 49, 88, 14, 54], ⟨234, true, (13953/100000)⟩⟩, ⟨.polynomial 56, [15, 32, 88, 16, 8], ⟨126, true, (95723/500000)⟩⟩, ⟨.polynomial 80, [89, 45, 8, 33, 9], ⟨269, true, (22171/125000)⟩⟩]
def state37 : List Endpoint := [⟨269, true, (22171/125000)⟩, ⟨126, true, (95723/500000)⟩, ⟨234, true, (13953/100000)⟩, ⟨29, true, (2349/20000)⟩, ⟨569, true, (356967/1000000)⟩, ⟨146, true, (215691/500000)⟩, ⟨134, true, (259433/500000)⟩, ⟨259, true, (469189/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 2, [97, 86, 15, 87, 72], ⟨358, true, (135377/1000000)⟩⟩, ⟨.polynomial 88, [44, 82, 15, 41, 62], ⟨45, true, (290391/1000000)⟩⟩, ⟨.polynomial 89, [44, 82, 0, 88, 58], ⟨48, true, (14927/100000)⟩⟩, ⟨.polynomial 57, [5, 83, 43, 89, 59], ⟨248, true, (62523/500000)⟩⟩, ⟨.polynomial 6, [10, 84, 90, 85, 60], ⟨148, true, (30173/200000)⟩⟩, ⟨.polynomial 7, [105, 55, 99, 22, 73], ⟨129, true, (107669/1000000)⟩⟩, ⟨.polynomial 81, [45, 81, 100, 54, 34], ⟨139, true, (152241/1000000)⟩⟩, ⟨.polynomial 82, [18, 85, 42, 55, 34], ⟨347, true, (8203/31250)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (8203/31250)⟩, ⟨139, true, (152241/1000000)⟩, ⟨129, true, (107669/1000000)⟩, ⟨148, true, (30173/200000)⟩, ⟨248, true, (62523/500000)⟩, ⟨48, true, (14927/100000)⟩, ⟨45, true, (290391/1000000)⟩, ⟨358, true, (135377/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [43, 83, 54, 86, 35], ⟨479, true, (74583/500000)⟩⟩, ⟨.polynomial 10, [18, 85, 3, 88, 67], ⟨149, true, (13611/125000)⟩⟩, ⟨.polynomial 11, [85, 107, 92, 23, 3, 105, 75], ⟨137, true, (85483/500000)⟩⟩, ⟨.polynomial 60, [51, 33, 92, 31, 28, 106, 70], ⟨47, true, (216961/1000000)⟩⟩, ⟨.polynomial 16, [49, 112, 105, 29, 9, 13, 69], ⟨46, true, (65089/500000)⟩⟩, ⟨.polynomial 17, [53, 97, 102, 19, 103, 98, 76], ⟨456, true, (226589/1000000)⟩⟩, ⟨.polynomial 83, [31, 52, 9, 106, 10, 98, 71], ⟨346, true, (29291/200000)⟩⟩, ⟨.polynomial 20, [112, 93, 110, 21, 31, 96, 83], ⟨357, true, (101221/500000)⟩⟩]
def state39 : List Endpoint := [⟨357, true, (101221/500000)⟩, ⟨346, true, (29291/200000)⟩, ⟨456, true, (226589/1000000)⟩, ⟨46, true, (65089/500000)⟩, ⟨47, true, (216961/1000000)⟩, ⟨137, true, (85483/500000)⟩, ⟨149, true, (13611/125000)⟩, ⟨479, true, (74583/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [61, 11, 49, 97, 24, 94, 77], ⟨578, true, (125339/1000000)⟩⟩, ⟨.polynomial 63, [51, 7, 47, 34, 17, 95, 40], ⟨279, true, (36711/200000)⟩⟩, ⟨.polynomial 74, [61, 22, 59, 107, 21, 4, 78], ⟨56, true, (42993/200000)⟩⟩, ⟨.polynomial 22, [62, 63, 36, 114, 119, 44, 87], ⟨257, true, (31629/200000)⟩⟩, ⟨.polynomial 64, [60, 95, 99, 38, 27, 98, 80], ⟨157, true, (59551/500000)⟩⟩, ⟨.polynomial 65, [38, 114, 35, 109, 121, 58, 95], ⟨168, true, (8739/40000)⟩⟩, ⟨.polynomial 24, [119, 97, 35, 104, 61, 41, 76], ⟨79, true, (173313/1000000)⟩⟩, ⟨.polynomial 25, [122, 10, 113], ⟨24, true, (158089/500000)⟩⟩]
def state40 : List Endpoint := [⟨24, true, (158089/500000)⟩, ⟨79, true, (173313/1000000)⟩, ⟨168, true, (8739/40000)⟩, ⟨157, true, (59551/500000)⟩, ⟨257, true, (31629/200000)⟩, ⟨56, true, (42993/200000)⟩, ⟨279, true, (36711/200000)⟩, ⟨578, true, (125339/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨24, true, (158089/500000)⟩, ⟨79, true, (173313/1000000)⟩, ⟨168, true, (8739/40000)⟩, ⟨157, true, (59551/500000)⟩, ⟨257, true, (31629/200000)⟩, ⟨56, true, (42993/200000)⟩, ⟨279, true, (36711/200000)⟩, ⟨578, true, (125339/1000000)⟩, ⟨357, true, (101221/500000)⟩, ⟨346, true, (29291/200000)⟩, ⟨456, true, (226589/1000000)⟩, ⟨46, true, (65089/500000)⟩, ⟨47, true, (216961/1000000)⟩, ⟨137, true, (85483/500000)⟩, ⟨149, true, (13611/125000)⟩, ⟨479, true, (74583/500000)⟩, ⟨347, true, (8203/31250)⟩, ⟨139, true, (152241/1000000)⟩, ⟨129, true, (107669/1000000)⟩, ⟨148, true, (30173/200000)⟩, ⟨248, true, (62523/500000)⟩, ⟨48, true, (14927/100000)⟩, ⟨358, true, (135377/1000000)⟩, ⟨126, true, (95723/500000)⟩, ⟨569, true, (356967/1000000)⟩, ⟨146, true, (215691/500000)⟩, ⟨258, true, (379303/1000000)⟩, ⟨247, false, (133687/250000)⟩, ⟨237, true, (7323/25000)⟩, ⟨38, true, (1573/5000)⟩, ⟨37, true, (40073/125000)⟩, ⟨124, true, (74951/100000)⟩, ⟨127, true, (119559/500000)⟩, ⟨579, true, (134571/1000000)⟩, ⟨27, true, (9029/62500)⟩, ⟨17, true, (194601/1000000)⟩, ⟨16, true, (38733/200000)⟩, ⟨679, true, (1652/15625)⟩, ⟨467, true, (101321/500000)⟩, ⟨247, true, (102039/250000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 29, 32, 34, 35, 39, 40, 41, 42, 43, 44, 46, 53, 54, 56, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 84, [83, 11, 9], ⟨34, true, (369633/1000000)⟩⟩, ⟨.polynomial 27, [13, 36, 66], ⟨14, true, (252281/500000)⟩⟩, ⟨.polynomial 75, [14, 3, 17], ⟨49, true, (6743/12500)⟩⟩, ⟨.polynomial 28, [85, 38, 6], ⟨15, true, (406703/1000000)⟩⟩, ⟨.polynomial 32, [81, 80, 14], ⟨245, true, (412589/1000000)⟩⟩, ⟨.polynomial 76, [44, 11, 20], ⟨249, true, (740877/1000000)⟩⟩, ⟨.polynomial 76, [45, 53, 12], ⟨479, false, (70683/250000)⟩⟩, ⟨.polynomial 77, [30, 82, 9], ⟨128, true, (502921/1000000)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (502921/1000000)⟩, ⟨479, false, (70683/250000)⟩, ⟨249, true, (740877/1000000)⟩, ⟨245, true, (412589/1000000)⟩, ⟨15, true, (406703/1000000)⟩, ⟨49, true, (6743/12500)⟩, ⟨14, true, (252281/500000)⟩, ⟨34, true, (369633/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 85, [24, 21, 73], ⟨134, true, (263231/500000)⟩⟩, ⟨.polynomial 36, [47, 24, 46], ⟨469, true, (7149/15625)⟩⟩, ⟨.polynomial 78, [38, 37], ⟨234, true, (139803/1000000)⟩⟩, ⟨.polynomial 67, [7], ⟨13, true, (406703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 89, 23, 98, 41, 90, 85], ⟨368, true, (6431/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 53, 18, 96, 94, 30, 76], ⟨169, true, (108113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [71, 85, 50, 97, 35, 87, 33], ⟨468, true, (110007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [71, 2, 95, 98, 97, 23, 22], ⟨567, true, (117143/1000000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (117143/1000000)⟩, ⟨468, true, (110007/1000000)⟩, ⟨169, true, (108113/1000000)⟩, ⟨368, true, (6431/50000)⟩, ⟨13, true, (406703/1000000)⟩, ⟨234, true, (139803/1000000)⟩, ⟨469, true, (7149/15625)⟩, ⟨134, true, (263231/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 19, 51, 98, 16, 11, 47], ⟨247, true, (410809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 20, 52, 99, 103, 93, 40], ⟨267, true, (107669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [71, 21, 53, 100, 103, 44, 10], ⟨278, true, (8591/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [71, 52, 20, 101, 30, 29, 9], ⟨467, true, (205733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 60, 96, 99, 54, 50, 102], ⟨67, true, (135139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [71, 92, 44, 100, 47, 43, 85], ⟨568, true, (6043/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 93, 45, 101, 28, 91, 84], ⟨679, true, (53247/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 33, 99, 100, 110, 21, 19], ⟨16, true, (196689/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (196689/1000000)⟩, ⟨679, true, (53247/500000)⟩, ⟨568, true, (6043/31250)⟩, ⟨67, true, (135139/1000000)⟩, ⟨467, true, (205733/1000000)⟩, ⟨278, true, (8591/25000)⟩, ⟨267, true, (107669/1000000)⟩, ⟨247, true, (410809/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [72, 89, 56, 7, 84, 79], ⟨17, false, (343481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 90, 57, 8, 73], ⟨127, false, (363057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 91, 58, 9, 15, 17], ⟨347, true, (264489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [75, 92, 59, 10, 75], ⟨147, false, (216939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [55, 8, 10, 105, 59, 60], ⟨126, true, (12031/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [56, 9, 11, 106, 23, 35], ⟨269, true, (90547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [57, 10, 12, 107, 78, 2], ⟨146, false, (18103/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [58, 11, 13, 108, 78, 24], ⟨469, false, (37217/62500)⟩⟩]
def state44 : List Endpoint := [⟨469, false, (37217/62500)⟩, ⟨146, false, (18103/31250)⟩, ⟨269, true, (90547/500000)⟩, ⟨126, true, (12031/62500)⟩, ⟨147, false, (216939/1000000)⟩, ⟨347, true, (264489/1000000)⟩, ⟨127, false, (363057/1000000)⟩, ⟨17, false, (343481/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨469, false, (37217/62500)⟩, ⟨146, false, (18103/31250)⟩, ⟨269, true, (90547/500000)⟩, ⟨126, true, (12031/62500)⟩, ⟨347, true, (264489/1000000)⟩, ⟨127, false, (363057/1000000)⟩, ⟨17, false, (343481/1000000)⟩, ⟨16, true, (196689/1000000)⟩, ⟨679, true, (53247/500000)⟩, ⟨568, true, (6043/31250)⟩, ⟨67, true, (135139/1000000)⟩, ⟨467, true, (205733/1000000)⟩, ⟨278, true, (8591/25000)⟩, ⟨267, true, (107669/1000000)⟩, ⟨247, true, (410809/1000000)⟩, ⟨567, true, (117143/1000000)⟩, ⟨468, true, (110007/1000000)⟩, ⟨169, true, (108113/1000000)⟩, ⟨368, true, (6431/50000)⟩, ⟨13, true, (406703/1000000)⟩, ⟨469, true, (7149/15625)⟩, ⟨245, true, (412589/1000000)⟩, ⟨49, true, (6743/12500)⟩, ⟨14, true, (252281/500000)⟩, ⟨34, true, (369633/1000000)⟩, ⟨24, true, (158089/500000)⟩, ⟨157, true, (59551/500000)⟩, ⟨257, true, (31629/200000)⟩, ⟨279, true, (36711/200000)⟩, ⟨47, true, (216961/1000000)⟩, ⟨137, true, (85483/500000)⟩, ⟨149, true, (13611/125000)⟩, ⟨479, true, (74583/500000)⟩, ⟨129, true, (107669/1000000)⟩, ⟨248, true, (62523/500000)⟩, ⟨569, true, (356967/1000000)⟩, ⟨146, true, (215691/500000)⟩, ⟨124, true, (74951/100000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨34, false, (19278426493/25000000000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 27, 29, 30, 31, 32, 35, 36, 38, 44, 45, 46, 47, 50, 52, 56, 57, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [45, 20, 2, 75, 45], ⟨269, false, (323907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [46, 33, 29, 15, 22, 65], ⟨457, true, (14259/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 34, 69, 6, 21, 25, 81], ⟨17, true, (4979/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 35, 70, 7, 72, 39, 20], ⟨167, true, (137259/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 0, 15, 67, 29, 89, 88], ⟨27, true, (3647/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 1, 16, 68, 69, 66, 40], ⟨579, true, (135377/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 14, 38, 17, 43, 9, 39], ⟨127, true, (30463/125000)⟩⟩, ⟨.polynomial 41, [20, 3], ⟨124, true, (375889/500000)⟩⟩]
def state45 : List Endpoint := [⟨124, true, (375889/500000)⟩, ⟨127, true, (30463/125000)⟩, ⟨579, true, (135377/1000000)⟩, ⟨27, true, (3647/25000)⟩, ⟨167, true, (137259/1000000)⟩, ⟨17, true, (4979/25000)⟩, ⟨457, true, (14259/125000)⟩, ⟨269, false, (323907/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [89, 18, 76], ⟨37, true, (321139/1000000)⟩⟩, ⟨.polynomial 45, [90, 87, 27], ⟨38, true, (15731/50000)⟩⟩, ⟨.polynomial 46, [39, 7, 73], ⟨14, true, (509121/1000000)⟩⟩, ⟨.polynomial 47, [91, 8, 37], ⟨15, true, (205631/500000)⟩⟩, ⟨.polynomial 69, [89, 15, 81], ⟨123, true, (5914/15625)⟩⟩, ⟨.polynomial 70, [90, 26, 81], ⟨237, true, (293669/1000000)⟩⟩, ⟨.polynomial 48, [60, 7, 77], ⟨247, false, (265081/500000)⟩⟩, ⟨.polynomial 86, [29, 43, 47], ⟨249, true, (74353/100000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (74353/100000)⟩, ⟨247, false, (265081/500000)⟩, ⟨237, true, (293669/1000000)⟩, ⟨123, true, (5914/15625)⟩, ⟨15, true, (205631/500000)⟩, ⟨14, true, (509121/1000000)⟩, ⟨38, true, (15731/50000)⟩, ⟨37, true, (321139/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [90, 89, 25], ⟨258, true, (23711/62500)⟩⟩, ⟨.polynomial 50, [44, 45, 11], ⟨259, true, (477077/1000000)⟩⟩, ⟨.polynomial 87, [22, 48, 81], ⟨134, true, (105691/200000)⟩⟩, ⟨.polynomial 90, [23, 86, 51], ⟨349, true, (101331/200000)⟩⟩, ⟨.polynomial 52, [83, 31, 16], ⟨146, true, (54499/125000)⟩⟩, ⟨.polynomial 91, [32, 53, 29], ⟨469, true, (461393/1000000)⟩⟩, ⟨.polynomial 53, [37, 16, 30], ⟨569, true, (179507/500000)⟩⟩, ⟨.polynomial 72, [48, 56, 108, 7, 69], ⟨29, true, (119039/1000000)⟩⟩]
def state47 : List Endpoint := [⟨29, true, (119039/1000000)⟩, ⟨569, true, (179507/500000)⟩, ⟨469, true, (461393/1000000)⟩, ⟨146, true, (54499/125000)⟩, ⟨349, true, (101331/200000)⟩, ⟨134, true, (105691/200000)⟩, ⟨259, true, (477077/1000000)⟩, ⟨258, true, (23711/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [11, 58, 100, 16, 66], ⟨234, true, (140693/1000000)⟩⟩, ⟨.polynomial 56, [17, 38, 100, 18, 10], ⟨126, true, (97713/500000)⟩⟩, ⟨.polynomial 80, [101, 54, 10, 39, 11], ⟨269, true, (229/1250)⟩⟩, ⟨.polynomial 2, [109, 98, 17, 99, 84], ⟨358, true, (135381/1000000)⟩⟩, ⟨.polynomial 88, [53, 94, 17, 49, 74], ⟨45, true, (11823/40000)⟩⟩, ⟨.polynomial 89, [53, 94, 0, 100, 70], ⟨48, true, (150939/1000000)⟩⟩, ⟨.polynomial 57, [5, 95, 51, 101, 71], ⟨248, true, (62771/500000)⟩⟩, ⟨.polynomial 6, [12, 96, 102, 97, 72], ⟨148, true, (1913/12500)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (1913/12500)⟩, ⟨248, true, (62771/500000)⟩, ⟨48, true, (150939/1000000)⟩, ⟨45, true, (11823/40000)⟩, ⟨358, true, (135381/1000000)⟩, ⟨269, true, (229/1250)⟩, ⟨126, true, (97713/500000)⟩, ⟨234, true, (140693/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 92, [103, 96, 12, 97, 73], ⟨489, true, (2126/15625)⟩⟩, ⟨.polynomial 7, [118, 64, 112, 25, 86], ⟨129, true, (108063/1000000)⟩⟩, ⟨.polynomial 81, [53, 94, 113, 64, 40], ⟨139, true, (19551/125000)⟩⟩, ⟨.polynomial 93, [110, 12, 109, 13, 34], ⟨456, true, (117777/500000)⟩⟩, ⟨.polynomial 82, [22, 99, 50, 66, 41], ⟨347, true, (134339/500000)⟩⟩, ⟨.polynomial 59, [51, 97, 65, 100, 42], ⟨479, true, (152251/1000000)⟩⟩, ⟨.polynomial 10, [22, 99, 4, 102, 81], ⟨149, true, (110447/1000000)⟩⟩, ⟨.polynomial 11, [99, 121, 106, 27, 4, 119, 89], ⟨137, true, (172531/1000000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (172531/1000000)⟩, ⟨149, true, (110447/1000000)⟩, ⟨479, true, (152251/1000000)⟩, ⟨347, true, (134339/500000)⟩, ⟨456, true, (117777/500000)⟩, ⟨139, true, (19551/125000)⟩, ⟨129, true, (108063/1000000)⟩, ⟨489, true, (2126/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [61, 37, 106, 35, 32, 120, 84], ⟨47, true, (55033/250000)⟩⟩, ⟨.polynomial 16, [57, 126, 119, 33, 11, 15, 83], ⟨46, true, (131571/1000000)⟩⟩, ⟨.polynomial 83, [34, 60, 10, 119, 11, 111, 84], ⟨346, true, (147121/1000000)⟩⟩, ⟨.polynomial 20, [125, 106, 123, 24, 34, 109, 96], ⟨357, true, (40751/200000)⟩⟩, ⟨.polynomial 63, [57, 5, 52, 36, 17, 107, 45], ⟨279, true, (9407/50000)⟩⟩, ⟨.polynomial 94, [72, 12, 57, 109, 28, 7, 90], ⟨578, true, (15901/125000)⟩⟩, ⟨.polynomial 74, [71, 23, 68, 120, 22, 10, 91], ⟨56, true, (13703/62500)⟩⟩, ⟨.polynomial 22, [72, 73, 39, 127, 132, 45, 100], ⟨257, true, (31911/200000)⟩⟩]
def state50 : List Endpoint := [⟨257, true, (31911/200000)⟩, ⟨56, true, (13703/62500)⟩, ⟨578, true, (15901/125000)⟩, ⟨279, true, (9407/50000)⟩, ⟨357, true, (40751/200000)⟩, ⟨346, true, (147121/1000000)⟩, ⟨46, true, (131571/1000000)⟩, ⟨47, true, (55033/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨257, true, (31911/200000)⟩, ⟨56, true, (13703/62500)⟩, ⟨578, true, (15901/125000)⟩, ⟨279, true, (9407/50000)⟩, ⟨357, true, (40751/200000)⟩, ⟨346, true, (147121/1000000)⟩, ⟨46, true, (131571/1000000)⟩, ⟨47, true, (55033/250000)⟩, ⟨137, true, (172531/1000000)⟩, ⟨149, true, (110447/1000000)⟩, ⟨479, true, (152251/1000000)⟩, ⟨347, true, (134339/500000)⟩, ⟨456, true, (117777/500000)⟩, ⟨139, true, (19551/125000)⟩, ⟨129, true, (108063/1000000)⟩, ⟨148, true, (1913/12500)⟩, ⟨248, true, (62771/500000)⟩, ⟨48, true, (150939/1000000)⟩, ⟨358, true, (135381/1000000)⟩, ⟨126, true, (97713/500000)⟩, ⟨569, true, (179507/500000)⟩, ⟨146, true, (54499/125000)⟩, ⟨259, true, (477077/1000000)⟩, ⟨258, true, (23711/62500)⟩, ⟨247, false, (265081/500000)⟩, ⟨237, true, (293669/1000000)⟩, ⟨15, true, (205631/500000)⟩, ⟨14, true, (509121/1000000)⟩, ⟨38, true, (15731/50000)⟩, ⟨124, true, (375889/500000)⟩, ⟨127, true, (30463/125000)⟩, ⟨579, true, (135377/1000000)⟩, ⟨27, true, (3647/25000)⟩, ⟨167, true, (137259/1000000)⟩, ⟨17, true, (4979/25000)⟩, ⟨16, true, (196689/1000000)⟩, ⟨679, true, (53247/500000)⟩, ⟨568, true, (6043/31250)⟩, ⟨467, true, (205733/1000000)⟩, ⟨267, true, (107669/1000000)⟩, ⟨247, true, (410809/1000000)⟩, ⟨368, true, (6431/50000)⟩, ⟨13, true, (406703/1000000)⟩, ⟨245, true, (412589/1000000)⟩, ⟨24, true, (158089/500000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨245, false, (32524773153/50000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨235, false, (717063/1000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 25, 27, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 55, 56, 57, 59, 61, 62, 66, 67, 69, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [43, 66, 70, 30, 22, 69, 52], ⟨157, true, (120537/1000000)⟩⟩, ⟨.polynomial 95, [45, 34, 28, 40, 92, 39, 54], ⟨67, true, (13537/100000)⟩⟩, ⟨.polynomial 96, [78, 86, 28, 43, 44, 39, 65], ⟨168, true, (44249/200000)⟩⟩, ⟨.polynomial 24, [91, 69, 29, 76, 45, 34, 49], ⟨79, true, (87933/500000)⟩⟩, ⟨.polynomial 25, [94, 10, 85], ⟨24, true, (317571/1000000)⟩⟩, ⟨.polynomial 84, [92, 11, 10], ⟨34, true, (92923/250000)⟩⟩, ⟨.polynomial 97, [93, 4, 80], ⟨37, true, (32137/100000)⟩⟩, ⟨.polynomial 27, [14, 41, 76], ⟨14, true, (128073/250000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (128073/250000)⟩, ⟨37, true, (32137/100000)⟩, ⟨34, true, (92923/250000)⟩, ⟨24, true, (317571/1000000)⟩, ⟨79, true, (87933/500000)⟩, ⟨168, true, (44249/200000)⟩, ⟨67, true, (13537/100000)⟩, ⟨157, true, (120537/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [15, 4, 18], ⟨49, true, (548249/1000000)⟩⟩, ⟨.polynomial 28, [95, 43, 8], ⟨15, true, (412697/1000000)⟩⟩, ⟨.polynomial 32, [91, 90, 22], ⟨245, true, (210777/500000)⟩⟩, ⟨.polynomial 76, [51, 14, 21], ⟨249, true, (939/1250)⟩⟩, ⟨.polynomial 76, [52, 64, 15], ⟨479, false, (137747/500000)⟩⟩, ⟨.polynomial 77, [32, 92, 10], ⟨128, true, (509671/1000000)⟩⟩, ⟨.polynomial 85, [25, 22, 83], ⟨134, true, (534209/1000000)⟩⟩, ⟨.polynomial 36, [53, 25, 51], ⟨469, true, (232239/500000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (232239/500000)⟩, ⟨134, true, (534209/1000000)⟩, ⟨128, true, (509671/1000000)⟩, ⟨479, false, (137747/500000)⟩, ⟨249, true, (939/1250)⟩, ⟨245, true, (210777/500000)⟩, ⟨15, true, (412697/1000000)⟩, ⟨49, true, (548249/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [41, 40], ⟨234, true, (141477/1000000)⟩⟩, ⟨.polynomial 67, [7], ⟨13, true, (412697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 99, 24, 108, 46, 100, 95], ⟨368, true, (8039/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 64, 20, 106, 104, 32, 86], ⟨169, true, (54749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [82, 95, 55, 107, 37, 97, 35], ⟨468, true, (110579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [82, 2, 105, 108, 107, 25, 23], ⟨567, true, (23537/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 21, 56, 108, 17, 11, 51], ⟨247, true, (415453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 22, 57, 109, 113, 103, 42], ⟨267, true, (54131/500000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (54131/500000)⟩, ⟨247, true, (415453/1000000)⟩, ⟨567, true, (23537/200000)⟩, ⟨468, true, (110579/1000000)⟩, ⟨169, true, (54749/500000)⟩, ⟨368, true, (8039/62500)⟩, ⟨13, true, (412697/1000000)⟩, ⟨234, true, (141477/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [82, 23, 58, 110, 113, 47, 10], ⟨278, true, (172701/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [82, 56, 21, 111, 31, 37, 9], ⟨467, true, (210481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 71, 106, 109, 58, 19, 112], ⟨67, true, (33897/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [82, 102, 46, 110, 50, 45, 95], ⟨568, true, (19339/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 103, 47, 111, 31, 101, 94], ⟨679, true, (107177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [83, 41, 109, 110, 120, 21, 19], ⟨16, true, (198651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [83, 99, 60, 7, 94, 90], ⟨17, false, (339513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [84, 100, 61, 8, 84], ⟨127, false, (358413/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, false, (358413/1000000)⟩, ⟨17, false, (339513/1000000)⟩, ⟨16, true, (198651/1000000)⟩, ⟨679, true, (107177/1000000)⟩, ⟨568, true, (19339/100000)⟩, ⟨67, true, (33897/250000)⟩, ⟨467, true, (210481/1000000)⟩, ⟨278, true, (172701/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨127, false, (358413/1000000)⟩, ⟨17, false, (339513/1000000)⟩, ⟨16, true, (198651/1000000)⟩, ⟨679, true, (107177/1000000)⟩, ⟨568, true, (19339/100000)⟩, ⟨67, true, (33897/250000)⟩, ⟨467, true, (210481/1000000)⟩, ⟨278, true, (172701/500000)⟩, ⟨267, true, (54131/500000)⟩, ⟨247, true, (415453/1000000)⟩, ⟨567, true, (23537/200000)⟩, ⟨468, true, (110579/1000000)⟩, ⟨169, true, (54749/500000)⟩, ⟨368, true, (8039/62500)⟩, ⟨13, true, (412697/1000000)⟩, ⟨234, true, (141477/1000000)⟩, ⟨469, true, (232239/500000)⟩, ⟨134, true, (534209/1000000)⟩, ⟨479, false, (137747/500000)⟩, ⟨249, true, (939/1250)⟩, ⟨245, true, (210777/500000)⟩, ⟨49, true, (548249/1000000)⟩, ⟨14, true, (128073/250000)⟩, ⟨34, true, (92923/250000)⟩, ⟨24, true, (317571/1000000)⟩, ⟨157, true, (120537/1000000)⟩, ⟨257, true, (31911/200000)⟩, ⟨56, true, (13703/62500)⟩, ⟨279, true, (9407/50000)⟩, ⟨47, true, (55033/250000)⟩, ⟨137, true, (172531/1000000)⟩, ⟨149, true, (110447/1000000)⟩, ⟨479, true, (152251/1000000)⟩, ⟨129, true, (108063/1000000)⟩, ⟨248, true, (62771/500000)⟩, ⟨569, true, (179507/500000)⟩, ⟨146, true, (54499/125000)⟩, ⟨247, false, (265081/500000)⟩, ⟨124, true, (375889/500000)⟩, ⟨127, true, (30463/125000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨24, false, (72320122877/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 31, 32, 33, 35, 39, 40, 41, 42, 46, 48, 52, 53, 56, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [48, 62, 39, 9, 15, 17], ⟨347, true, (135601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [49, 63, 40, 10, 49], ⟨147, false, (207709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [39, 8, 10, 76, 60, 31], ⟨46, false, (320311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 9, 11, 77, 41, 42], ⟨126, true, (196267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [41, 10, 12, 78, 23, 32], ⟨269, true, (93201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [42, 11, 13, 79, 53, 3], ⟨146, false, (574219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [43, 12, 14, 80, 53, 24], ⟨469, false, (590811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [54, 23, 2, 81, 54], ⟨269, false, (63393/200000)⟩⟩]
def state55 : List Endpoint := [⟨269, false, (63393/200000)⟩, ⟨469, false, (590811/1000000)⟩, ⟨146, false, (574219/1000000)⟩, ⟨269, true, (93201/500000)⟩, ⟨126, true, (196267/1000000)⟩, ⟨46, false, (320311/1000000)⟩, ⟨147, false, (207709/1000000)⟩, ⟨347, true, (135601/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 40, 74, 7, 22, 30, 86], ⟨17, true, (202403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 41, 75, 8, 77, 45, 21], ⟨167, true, (13839/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [4, 0, 16, 72, 34, 94, 93], ⟨27, true, (73561/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 1, 17, 73, 74, 71, 46], ⟨579, true, (136083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 15, 44, 18, 50, 8, 45], ⟨127, true, (247567/1000000)⟩⟩, ⟨.polynomial 44, [93, 18, 80], ⟨37, true, (80397/250000)⟩⟩, ⟨.polynomial 46, [43, 5, 76], ⟨14, true, (103107/200000)⟩⟩, ⟨.polynomial 47, [94, 6, 40], ⟨15, true, (20797/50000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (20797/50000)⟩, ⟨14, true, (103107/200000)⟩, ⟨37, true, (80397/250000)⟩, ⟨127, true, (247567/1000000)⟩, ⟨579, true, (136083/1000000)⟩, ⟨27, true, (73561/500000)⟩, ⟨167, true, (13839/100000)⟩, ⟨17, true, (202403/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 69, [92, 12, 84], ⟨123, true, (382267/1000000)⟩⟩, ⟨.polynomial 70, [93, 25, 84], ⟨237, true, (147131/500000)⟩⟩, ⟨.polynomial 48, [27, 5, 80], ⟨124, true, (37801/50000)⟩⟩, ⟨.polynomial 48, [67, 6, 81], ⟨247, false, (526299/1000000)⟩⟩, ⟨.polynomial 86, [29, 48, 52], ⟨249, true, (188961/250000)⟩⟩, ⟨.polynomial 49, [94, 93, 25], ⟨258, true, (37939/100000)⟩⟩, ⟨.polynomial 50, [48, 50, 10], ⟨259, true, (241889/500000)⟩⟩, ⟨.polynomial 87, [22, 53, 85], ⟨134, true, (536733/1000000)⟩⟩]
def state57 : List Endpoint := [⟨134, true, (536733/1000000)⟩, ⟨259, true, (241889/500000)⟩, ⟨258, true, (37939/100000)⟩, ⟨249, true, (188961/250000)⟩, ⟨247, false, (526299/1000000)⟩, ⟨124, true, (37801/50000)⟩, ⟨237, true, (147131/500000)⟩, ⟨123, true, (382267/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [23, 90, 56], ⟨349, true, (516453/1000000)⟩⟩, ⟨.polynomial 52, [87, 31, 15], ⟨146, true, (441871/1000000)⟩⟩, ⟨.polynomial 91, [32, 58, 29], ⟨469, true, (469909/1000000)⟩⟩, ⟨.polynomial 53, [37, 15, 30], ⟨569, true, (72189/200000)⟩⟩, ⟨.polynomial 72, [52, 61, 112, 7, 76], ⟨29, true, (120677/1000000)⟩⟩, ⟨.polynomial 73, [12, 63, 104, 10, 73], ⟨234, true, (141959/1000000)⟩⟩, ⟨.polynomial 56, [11, 38, 104, 17, 10], ⟨126, true, (199263/1000000)⟩⟩, ⟨.polynomial 80, [105, 59, 10, 39, 11], ⟨269, true, (7549/40000)⟩⟩]
def state58 : List Endpoint := [⟨269, true, (7549/40000)⟩, ⟨126, true, (199263/1000000)⟩, ⟨234, true, (141959/1000000)⟩, ⟨29, true, (120677/1000000)⟩, ⟨569, true, (72189/200000)⟩, ⟨469, true, (469909/1000000)⟩, ⟨146, true, (441871/1000000)⟩, ⟨349, true, (516453/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 88, [56, 97, 17, 52, 80], ⟨45, true, (152097/500000)⟩⟩, ⟨.polynomial 89, [56, 97, 0, 103, 76], ⟨48, true, (153361/1000000)⟩⟩, ⟨.polynomial 57, [4, 98, 54, 104, 77], ⟨248, true, (127863/1000000)⟩⟩, ⟨.polynomial 6, [11, 99, 105, 100, 78], ⟨148, true, (154919/1000000)⟩⟩, ⟨.polynomial 92, [106, 99, 11, 100, 79], ⟨489, true, (138287/1000000)⟩⟩, ⟨.polynomial 7, [121, 68, 115, 18, 90], ⟨129, true, (108791/1000000)⟩⟩, ⟨.polynomial 81, [52, 97, 116, 68, 39], ⟨139, true, (80153/500000)⟩⟩, ⟨.polynomial 93, [113, 11, 112, 12, 31], ⟨456, true, (243779/1000000)⟩⟩]
def state59 : List Endpoint := [⟨456, true, (243779/1000000)⟩, ⟨139, true, (80153/500000)⟩, ⟨129, true, (108791/1000000)⟩, ⟨489, true, (138287/1000000)⟩, ⟨148, true, (154919/1000000)⟩, ⟨248, true, (127863/1000000)⟩, ⟨48, true, (153361/1000000)⟩, ⟨45, true, (152097/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨456, true, (243779/1000000)⟩, ⟨139, true, (80153/500000)⟩, ⟨129, true, (108791/1000000)⟩, ⟨489, true, (138287/1000000)⟩, ⟨148, true, (154919/1000000)⟩, ⟨248, true, (127863/1000000)⟩, ⟨48, true, (153361/1000000)⟩, ⟨269, true, (7549/40000)⟩, ⟨126, true, (199263/1000000)⟩, ⟨29, true, (120677/1000000)⟩, ⟨569, true, (72189/200000)⟩, ⟨146, true, (441871/1000000)⟩, ⟨349, true, (516453/1000000)⟩, ⟨259, true, (241889/500000)⟩, ⟨258, true, (37939/100000)⟩, ⟨249, true, (188961/250000)⟩, ⟨124, true, (37801/50000)⟩, ⟨237, true, (147131/500000)⟩, ⟨15, true, (20797/50000)⟩, ⟨14, true, (103107/200000)⟩, ⟨37, true, (80397/250000)⟩, ⟨127, true, (247567/1000000)⟩, ⟨579, true, (136083/1000000)⟩, ⟨27, true, (73561/500000)⟩, ⟨167, true, (13839/100000)⟩, ⟨17, true, (202403/1000000)⟩, ⟨269, false, (63393/200000)⟩, ⟨146, false, (574219/1000000)⟩, ⟨46, false, (320311/1000000)⟩, ⟨127, false, (358413/1000000)⟩, ⟨16, true, (198651/1000000)⟩, ⟨679, true, (107177/1000000)⟩, ⟨568, true, (19339/100000)⟩, ⟨467, true, (210481/1000000)⟩, ⟨278, true, (172701/500000)⟩, ⟨267, true, (54131/500000)⟩, ⟨247, true, (415453/1000000)⟩, ⟨468, true, (110579/1000000)⟩, ⟨368, true, (8039/62500)⟩, ⟨13, true, (412697/1000000)⟩, ⟨245, true, (210777/500000)⟩, ⟨49, true, (548249/1000000)⟩, ⟨24, true, (317571/1000000)⟩, ⟨157, true, (120537/1000000)⟩, ⟨257, true, (31911/200000)⟩, ⟨56, true, (13703/62500)⟩, ⟨279, true, (9407/50000)⟩, ⟨137, true, (172531/1000000)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (590137/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7869/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 40, 42, 43, 44, 46, 47, 48, 49, 51, 53, 54, 60, 61, 64, 65, 66, 67, 68, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [17, 69, 36, 47, 29], ⟨347, true, (138171/500000)⟩⟩, ⟨.polynomial 59, [37, 67, 47, 70, 30], ⟨479, true, (78309/500000)⟩⟩, ⟨.polynomial 10, [17, 69, 4, 72, 55], ⟨149, true, (112139/1000000)⟩⟩, ⟨.polynomial 11, [69, 91, 76, 21, 4, 89, 61], ⟨137, true, (173809/1000000)⟩⟩, ⟨.polynomial 98, [82, 88, 75, 91, 81, 49, 32], ⟨358, true, (136353/1000000)⟩⟩, ⟨.polynomial 60, [45, 30, 77, 28, 21, 91, 59], ⟨47, true, (112433/500000)⟩⟩, ⟨.polynomial 16, [43, 97, 90, 22, 12, 14, 58], ⟨46, true, (66691/500000)⟩⟩, ⟨.polynomial 99, [29, 88, 5, 87, 77, 42, 33], ⟨457, true, (23529/200000)⟩⟩]
def state60 : List Endpoint := [⟨457, true, (23529/200000)⟩, ⟨46, true, (66691/500000)⟩, ⟨47, true, (112433/500000)⟩, ⟨358, true, (136353/1000000)⟩, ⟨137, true, (173809/1000000)⟩, ⟨149, true, (112139/1000000)⟩, ⟨479, true, (78309/500000)⟩, ⟨347, true, (138171/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 83, [24, 46, 12, 91, 13, 83, 60], ⟨346, true, (18531/125000)⟩⟩, ⟨.polynomial 63, [44, 6, 40, 25, 16, 78, 36], ⟨279, true, (96409/500000)⟩⟩, ⟨.polynomial 100, [98, 8, 96, 22, 30, 80, 70], ⟨357, true, (103113/500000)⟩⟩, ⟨.polynomial 94, [55, 14, 45, 81, 25, 9, 66], ⟨578, true, (64959/500000)⟩⟩, ⟨.polynomial 74, [54, 22, 53, 92, 21, 12, 67], ⟨56, true, (111517/500000)⟩⟩, ⟨.polynomial 22, [55, 56, 29, 99, 104, 5, 74], ⟨257, true, (1291/8000)⟩⟩, ⟨.polynomial 64, [54, 80, 84, 35, 27, 83, 69], ⟨157, true, (61307/500000)⟩⟩, ⟨.polynomial 95, [57, 39, 34, 50, 106, 48, 71], ⟨67, true, (2151/15625)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (2151/15625)⟩, ⟨157, true, (61307/500000)⟩, ⟨257, true, (1291/8000)⟩, ⟨56, true, (111517/500000)⟩, ⟨578, true, (64959/500000)⟩, ⟨357, true, (103113/500000)⟩, ⟨279, true, (96409/500000)⟩, ⟨346, true, (18531/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 96, [92, 100, 34, 54, 55, 48, 80], ⟨168, true, (223343/1000000)⟩⟩, ⟨.polynomial 24, [105, 83, 35, 90, 56, 39, 66], ⟨79, true, (177691/1000000)⟩⟩, ⟨.polynomial 25, [108, 11, 99], ⟨24, true, (159691/500000)⟩⟩, ⟨.polynomial 84, [106, 12, 10], ⟨34, true, (37463/100000)⟩⟩, ⟨.polynomial 97, [107, 4, 94], ⟨37, true, (20229/62500)⟩⟩, ⟨.polynomial 27, [15, 46, 90], ⟨14, true, (520269/1000000)⟩⟩, ⟨.polynomial 75, [16, 4, 20], ⟨49, true, (22367/40000)⟩⟩, ⟨.polynomial 28, [109, 48, 8], ⟨15, true, (418017/1000000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (418017/1000000)⟩, ⟨49, true, (22367/40000)⟩, ⟨14, true, (520269/1000000)⟩, ⟨37, true, (20229/62500)⟩, ⟨34, true, (37463/100000)⟩, ⟨24, true, (159691/500000)⟩, ⟨79, true, (177691/1000000)⟩, ⟨168, true, (223343/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨15, true, (418017/1000000)⟩, ⟨49, true, (22367/40000)⟩, ⟨14, true, (520269/1000000)⟩, ⟨37, true, (20229/62500)⟩, ⟨34, true, (37463/100000)⟩, ⟨24, true, (159691/500000)⟩, ⟨79, true, (177691/1000000)⟩, ⟨168, true, (223343/1000000)⟩, ⟨157, true, (61307/500000)⟩, ⟨257, true, (1291/8000)⟩, ⟨56, true, (111517/500000)⟩, ⟨578, true, (64959/500000)⟩, ⟨357, true, (103113/500000)⟩, ⟨279, true, (96409/500000)⟩, ⟨46, true, (66691/500000)⟩, ⟨47, true, (112433/500000)⟩, ⟨358, true, (136353/1000000)⟩, ⟨137, true, (173809/1000000)⟩, ⟨149, true, (112139/1000000)⟩, ⟨479, true, (78309/500000)⟩, ⟨347, true, (138171/500000)⟩, ⟨456, true, (243779/1000000)⟩, ⟨139, true, (80153/500000)⟩, ⟨129, true, (108791/1000000)⟩, ⟨148, true, (154919/1000000)⟩, ⟨248, true, (127863/1000000)⟩, ⟨48, true, (153361/1000000)⟩, ⟨126, true, (199263/1000000)⟩, ⟨569, true, (72189/200000)⟩, ⟨146, true, (441871/1000000)⟩, ⟨258, true, (37939/100000)⟩, ⟨124, true, (37801/50000)⟩, ⟨237, true, (147131/500000)⟩, ⟨127, true, (247567/1000000)⟩, ⟨579, true, (136083/1000000)⟩, ⟨17, true, (202403/1000000)⟩, ⟨16, true, (198651/1000000)⟩, ⟨679, true, (107177/1000000)⟩, ⟨467, true, (210481/1000000)⟩, ⟨247, true, (415453/1000000)⟩, ⟨368, true, (8039/62500)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨12, false, (38760146673/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3087355763697/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 35, 38, 40, 41, 45, 46, 49, 54, 55, 57, 60, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 32, [72, 71, 21], ⟨245, true, (429779/1000000)⟩⟩, ⟨.polynomial 76, [49, 14, 20], ⟨247, false, (525007/1000000)⟩⟩, ⟨.polynomial 76, [41, 15, 21], ⟨249, true, (764889/1000000)⟩⟩, ⟨.polynomial 76, [42, 51, 16], ⟨479, false, (66543/250000)⟩⟩, ⟨.polynomial 77, [31, 74, 11], ⟨128, true, (257803/500000)⟩⟩, ⟨.polynomial 85, [25, 22, 67], ⟨134, true, (543151/1000000)⟩⟩, ⟨.polynomial 36, [44, 25, 43], ⟨469, true, (118569/250000)⟩⟩, ⟨.polynomial 78, [39, 5], ⟨234, true, (28649/200000)⟩⟩]
def state63 : List Endpoint := [⟨234, true, (28649/200000)⟩, ⟨469, true, (118569/250000)⟩, ⟨134, true, (543151/1000000)⟩, ⟨128, true, (257803/500000)⟩, ⟨479, false, (66543/250000)⟩, ⟨249, true, (764889/1000000)⟩, ⟨247, false, (525007/1000000)⟩, ⟨245, true, (429779/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 67, [8], ⟨13, true, (418017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 50, 19, 87, 85, 31, 69], ⟨169, true, (22163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 78, 46, 88, 36, 79, 34], ⟨468, true, (5561/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [66, 51, 86, 89, 88, 23, 22], ⟨567, true, (14821/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 20, 47, 89, 17, 11, 43], ⟨247, true, (210123/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 21, 48, 90, 94, 84, 40], ⟨267, true, (54417/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [66, 22, 49, 91, 94, 44, 9], ⟨278, true, (86703/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 49, 21, 92, 29, 36, 8], ⟨467, true, (53903/250000)⟩⟩]
def state64 : List Endpoint := [⟨467, true, (53903/250000)⟩, ⟨278, true, (86703/250000)⟩, ⟨267, true, (54417/500000)⟩, ⟨247, true, (210123/500000)⟩, ⟨567, true, (14821/125000)⟩, ⟨468, true, (5561/50000)⟩, ⟨169, true, (22163/200000)⟩, ⟨13, true, (418017/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [66, 84, 43, 90, 46, 32, 77], ⟨568, true, (97037/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 85, 44, 91, 30, 83, 76], ⟨679, true, (53937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, false⟩, [67, 80, 51, 5, 76, 72], ⟨17, false, (167709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 81, 52, 6, 68], ⟨127, false, (17681/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 82, 53, 7, 12, 14], ⟨347, true, (6967/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [70, 83, 54, 8, 70], ⟨147, false, (199053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [20, 6, 8, 94, 104, 24, 57], ⟨16, true, (25119/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [21, 7, 9, 95, 54, 56], ⟨126, true, (200577/1000000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (200577/1000000)⟩, ⟨16, true, (25119/125000)⟩, ⟨147, false, (199053/1000000)⟩, ⟨347, true, (6967/25000)⟩, ⟨127, false, (17681/50000)⟩, ⟨17, false, (167709/500000)⟩, ⟨679, true, (53937/500000)⟩, ⟨568, true, (97037/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 8, 10, 96, 21, 37], ⟨269, true, (192717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [23, 9, 11, 97, 74, 3], ⟨146, false, (142217/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [24, 10, 12, 98, 74, 22], ⟨469, false, (292711/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [75, 20, 2, 99, 75], ⟨269, false, (307167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [76, 47, 41, 15, 76], ⟨279, false, (297579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [72, 48, 95, 8, 20, 31, 105], ⟨17, true, (206111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 49, 96, 9, 98, 59, 20], ⟨167, true, (34921/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 0, 15, 93, 36, 113, 112], ⟨27, true, (148587/1000000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (148587/1000000)⟩, ⟨167, true, (34921/250000)⟩, ⟨17, true, (206111/1000000)⟩, ⟨279, false, (297579/1000000)⟩, ⟨269, false, (307167/1000000)⟩, ⟨469, false, (292711/500000)⟩, ⟨146, false, (142217/250000)⟩, ⟨269, true, (192717/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨27, true, (148587/1000000)⟩, ⟨167, true, (34921/250000)⟩, ⟨17, true, (206111/1000000)⟩, ⟨279, false, (297579/1000000)⟩, ⟨269, false, (307167/1000000)⟩, ⟨469, false, (292711/500000)⟩, ⟨146, false, (142217/250000)⟩, ⟨126, true, (200577/1000000)⟩, ⟨16, true, (25119/125000)⟩, ⟨347, true, (6967/25000)⟩, ⟨127, false, (17681/50000)⟩, ⟨17, false, (167709/500000)⟩, ⟨679, true, (53937/500000)⟩, ⟨568, true, (97037/500000)⟩, ⟨467, true, (53903/250000)⟩, ⟨278, true, (86703/250000)⟩, ⟨267, true, (54417/500000)⟩, ⟨247, true, (210123/500000)⟩, ⟨567, true, (14821/125000)⟩, ⟨468, true, (5561/50000)⟩, ⟨13, true, (418017/1000000)⟩, ⟨245, true, (429779/1000000)⟩, ⟨49, true, (22367/40000)⟩, ⟨37, true, (20229/62500)⟩, ⟨34, true, (37463/100000)⟩, ⟨24, true, (159691/500000)⟩, ⟨157, true, (61307/500000)⟩, ⟨257, true, (1291/8000)⟩, ⟨279, true, (96409/500000)⟩, ⟨47, true, (112433/500000)⟩, ⟨137, true, (173809/1000000)⟩, ⟨149, true, (112139/1000000)⟩, ⟨479, true, (78309/500000)⟩, ⟨129, true, (108791/1000000)⟩, ⟨248, true, (127863/1000000)⟩, ⟨569, true, (72189/200000)⟩, ⟨124, true, (37801/50000)⟩, ⟨368, true, (8039/62500)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨259, false, (717063/1000000)⟩, ⟨125, false, (49228075153/62500000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨49, false, (82610196877/100000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 31, 33, 35, 36, 37, 40, 41, 45, 47, 49, 50, 51, 55, 57, 60, 63, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 1, 14, 57, 58, 56, 35], ⟨579, true, (34201/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 13, 33, 15, 37, 8, 34], ⟨127, true, (252609/1000000)⟩⟩, ⟨.polynomial 46, [31, 4, 59], ⟨14, true, (523977/1000000)⟩⟩, ⟨.polynomial 47, [75, 5, 29], ⟨15, true, (16869/40000)⟩⟩, ⟨.polynomial 69, [73, 11, 67], ⟨123, true, (386577/1000000)⟩⟩, ⟨.polynomial 70, [74, 21, 67], ⟨237, true, (147417/500000)⟩⟩, ⟨.polynomial 48, [23, 4, 63], ⟨124, true, (153171/200000)⟩⟩, ⟨.polynomial 48, [53, 5, 64], ⟨247, false, (521257/1000000)⟩⟩]
def state67 : List Endpoint := [⟨247, false, (521257/1000000)⟩, ⟨124, true, (153171/200000)⟩, ⟨237, true, (147417/500000)⟩, ⟨123, true, (386577/1000000)⟩, ⟨15, true, (16869/40000)⟩, ⟨14, true, (523977/1000000)⟩, ⟨127, true, (252609/1000000)⟩, ⟨579, true, (34201/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 86, [25, 36, 40], ⟨249, true, (384841/500000)⟩⟩, ⟨.polynomial 49, [75, 74, 22], ⟨258, true, (190037/500000)⟩⟩, ⟨.polynomial 50, [37, 38, 9], ⟨259, true, (490997/1000000)⟩⟩, ⟨.polynomial 87, [20, 41, 68], ⟨134, true, (545489/1000000)⟩⟩, ⟨.polynomial 90, [21, 73, 44], ⟨349, true, (264149/500000)⟩⟩, ⟨.polynomial 52, [70, 27, 14], ⟨146, true, (56037/125000)⟩⟩, ⟨.polynomial 91, [28, 46, 26], ⟨469, true, (60013/125000)⟩⟩, ⟨.polynomial 53, [33, 14, 27], ⟨569, true, (181623/500000)⟩⟩]
def state68 : List Endpoint := [⟨569, true, (181623/500000)⟩, ⟨469, true, (60013/125000)⟩, ⟨146, true, (56037/125000)⟩, ⟨349, true, (264149/500000)⟩, ⟨134, true, (545489/1000000)⟩, ⟨259, true, (490997/1000000)⟩, ⟨258, true, (190037/500000)⟩, ⟨249, true, (384841/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [41, 49, 91, 7, 62], ⟨29, true, (3833/31250)⟩⟩, ⟨.polynomial 101, [42, 33, 17, 84, 9], ⟨26, true, (46597/500000)⟩⟩, ⟨.polynomial 73, [13, 52, 86, 11, 60], ⟨234, true, (144783/1000000)⟩⟩, ⟨.polynomial 56, [12, 35, 86, 17, 11], ⟨126, true, (204973/1000000)⟩⟩, ⟨.polynomial 80, [87, 48, 11, 36, 12], ⟨269, true, (6097/31250)⟩⟩, ⟨.polynomial 88, [46, 81, 18, 42, 67], ⟨45, true, (39197/125000)⟩⟩, ⟨.polynomial 89, [46, 81, 0, 86, 63], ⟨48, true, (156157/1000000)⟩⟩, ⟨.polynomial 57, [4, 82, 44, 87, 64], ⟨248, true, (130371/1000000)⟩⟩]
def state69 : List Endpoint := [⟨248, true, (130371/1000000)⟩, ⟨48, true, (156157/1000000)⟩, ⟨45, true, (39197/125000)⟩, ⟨269, true, (6097/31250)⟩, ⟨126, true, (204973/1000000)⟩, ⟨234, true, (144783/1000000)⟩, ⟨26, true, (46597/500000)⟩, ⟨29, true, (3833/31250)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 6, [12, 83, 88, 84, 65], ⟨148, true, (31381/200000)⟩⟩, ⟨.polynomial 92, [89, 83, 12, 84, 66], ⟨489, true, (5639/40000)⟩⟩, ⟨.polynomial 7, [101, 57, 97, 19, 77], ⟨129, true, (110239/1000000)⟩⟩, ⟨.polynomial 81, [47, 82, 98, 57, 38], ⟨139, true, (164093/1000000)⟩⟩, ⟨.polynomial 93, [95, 12, 94, 13, 32], ⟨456, true, (127669/500000)⟩⟩, ⟨.polynomial 102, [23, 61, 46, 90, 32], ⟨347, true, (286509/1000000)⟩⟩, ⟨.polynomial 59, [47, 85, 58, 87, 40], ⟨479, true, (10077/62500)⟩⟩, ⟨.polynomial 10, [22, 87, 4, 89, 74], ⟨149, true, (114121/1000000)⟩⟩]
def state70 : List Endpoint := [⟨149, true, (114121/1000000)⟩, ⟨479, true, (10077/62500)⟩, ⟨347, true, (286509/1000000)⟩, ⟨456, true, (127669/500000)⟩, ⟨139, true, (164093/1000000)⟩, ⟨129, true, (110239/1000000)⟩, ⟨489, true, (5639/40000)⟩, ⟨148, true, (31381/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 60, [53, 34, 92, 32, 25, 104, 76], ⟨47, true, (57609/250000)⟩⟩, ⟨.polynomial 16, [52, 108, 103, 26, 10, 13, 75], ⟨46, true, (13629/100000)⟩⟩, ⟨.polynomial 99, [33, 101, 3, 100, 92, 50, 38], ⟨457, true, (61593/500000)⟩⟩, ⟨.polynomial 83, [28, 72, 10, 104, 11, 98, 77], ⟨346, true, (37567/250000)⟩⟩, ⟨.polynomial 63, [52, 4, 48, 29, 15, 93, 42], ⟨279, true, (198957/1000000)⟩⟩, ⟨.polynomial 100, [111, 6, 109, 24, 60, 95, 87], ⟨357, true, (211089/1000000)⟩⟩, ⟨.polynomial 94, [65, 12, 53, 96, 28, 7, 83], ⟨578, true, (6649/50000)⟩⟩, ⟨.polynomial 74, [64, 23, 61, 105, 22, 10, 84], ⟨56, true, (227957/1000000)⟩⟩]
def state71 : List Endpoint := [⟨56, true, (227957/1000000)⟩, ⟨578, true, (6649/50000)⟩, ⟨357, true, (211089/1000000)⟩, ⟨279, true, (198957/1000000)⟩, ⟨346, true, (37567/250000)⟩, ⟨457, true, (61593/500000)⟩, ⟨46, true, (13629/100000)⟩, ⟨47, true, (57609/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨56, true, (227957/1000000)⟩, ⟨578, true, (6649/50000)⟩, ⟨357, true, (211089/1000000)⟩, ⟨279, true, (198957/1000000)⟩, ⟨346, true, (37567/250000)⟩, ⟨457, true, (61593/500000)⟩, ⟨46, true, (13629/100000)⟩, ⟨47, true, (57609/250000)⟩, ⟨479, true, (10077/62500)⟩, ⟨347, true, (286509/1000000)⟩, ⟨456, true, (127669/500000)⟩, ⟨139, true, (164093/1000000)⟩, ⟨129, true, (110239/1000000)⟩, ⟨148, true, (31381/200000)⟩, ⟨48, true, (156157/1000000)⟩, ⟨126, true, (204973/1000000)⟩, ⟨26, true, (46597/500000)⟩, ⟨569, true, (181623/500000)⟩, ⟨146, true, (56037/125000)⟩, ⟨259, true, (490997/1000000)⟩, ⟨124, true, (153171/200000)⟩, ⟨237, true, (147417/500000)⟩, ⟨15, true, (16869/40000)⟩, ⟨127, true, (252609/1000000)⟩, ⟨579, true, (34201/250000)⟩, ⟨27, true, (148587/1000000)⟩, ⟨17, true, (206111/1000000)⟩, ⟨16, true, (25119/125000)⟩, ⟨679, true, (53937/500000)⟩, ⟨467, true, (53903/250000)⟩, ⟨247, true, (210123/500000)⟩, ⟨13, true, (418017/1000000)⟩, ⟨245, true, (429779/1000000)⟩, ⟨24, true, (159691/500000)⟩, ⟨157, true, (61307/500000)⟩, ⟨368, true, (8039/62500)⟩, ⟨356, true, (175871/1000000)⟩, ⟨135, false, (42131/50000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨14, false, (370347/500000)⟩, ⟨38, false, (150184470413/275000000000)⟩, ⟨13, false, (15603089457/25000000000)⟩, ⟨35, false, (42131/50000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (590137/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 20, 22, 24, 26, 29, 33, 34, 36, 38, 39, 40, 42, 48, 52, 54, 57, 60, 61, 65, 66, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 22, [33, 34, 20, 64, 67, 5, 46], ⟨257, true, (10281/62500)⟩⟩, ⟨.polynomial 64, [33, 51, 54, 24, 20, 53, 42], ⟨157, true, (124793/1000000)⟩⟩, ⟨.polynomial 24, [68, 52, 24, 58, 33, 26, 39], ⟨79, true, (89773/500000)⟩⟩, ⟨.polynomial 25, [19, 9, 63], ⟨24, true, (80621/250000)⟩⟩, ⟨.polynomial 84, [69, 10, 8], ⟨34, true, (189779/500000)⟩⟩, ⟨.polynomial 27, [12, 31, 57], ⟨14, true, (529547/1000000)⟩⟩, ⟨.polynomial 28, [70, 32, 4], ⟨15, true, (13247/31250)⟩⟩, ⟨.polynomial 32, [67, 66, 17], ⟨245, true, (220669/500000)⟩⟩]
def state72 : List Endpoint := [⟨245, true, (220669/500000)⟩, ⟨15, true, (13247/31250)⟩, ⟨14, true, (529547/1000000)⟩, ⟨34, true, (189779/500000)⟩, ⟨24, true, (80621/250000)⟩, ⟨79, true, (89773/500000)⟩, ⟨157, true, (124793/1000000)⟩, ⟨257, true, (10281/62500)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 76, [49, 11, 16], ⟨247, false, (257127/500000)⟩⟩, ⟨.polynomial 76, [39, 12, 17], ⟨249, true, (156087/200000)⟩⟩, ⟨.polynomial 76, [40, 51, 13], ⟨479, false, (6381/25000)⟩⟩, ⟨.polynomial 103, [20, 67, 19], ⟨349, true, (540741/1000000)⟩⟩, ⟨.polynomial 36, [41, 20, 40], ⟨469, true, (242359/500000)⟩⟩, ⟨.polynomial 78, [34, 4], ⟨234, true, (146623/1000000)⟩⟩, ⟨.polynomial 67, [7], ⟨13, true, (13247/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 51, 15, 80, 78, 26, 66], ⟨169, true, (112233/1000000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (112233/1000000)⟩, ⟨13, true, (13247/31250)⟩, ⟨234, true, (146623/1000000)⟩, ⟨469, true, (242359/500000)⟩, ⟨349, true, (540741/1000000)⟩, ⟨479, false, (6381/25000)⟩, ⟨249, true, (156087/200000)⟩, ⟨247, false, (257127/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 73, 43, 81, 30, 74, 29], ⟨468, true, (111933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [64, 52, 79, 82, 81, 19, 18], ⟨567, true, (119917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 16, 44, 82, 14, 10, 38], ⟨247, true, (2139/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 17, 45, 83, 35, 78, 34], ⟨267, true, (109723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [64, 44, 17, 84, 26, 30, 7], ⟨467, true, (11123/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 78, 36, 82, 24, 77, 71], ⟨679, true, (108789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 74, 45, 3, 64], ⟨127, false, (173033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [65, 75, 46, 4, 65], ⟨147, false, (186457/1000000)⟩⟩]
def state74 : List Endpoint := [⟨147, false, (186457/1000000)⟩, ⟨127, false, (173033/500000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨467, true, (11123/50000)⟩, ⟨267, true, (109723/1000000)⟩, ⟨247, true, (2139/5000)⟩, ⟨567, true, (119917/1000000)⟩, ⟨468, true, (111933/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨147, false, (186457/1000000)⟩, ⟨127, false, (173033/500000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨467, true, (11123/50000)⟩, ⟨267, true, (109723/1000000)⟩, ⟨247, true, (2139/5000)⟩, ⟨567, true, (119917/1000000)⟩, ⟨468, true, (111933/1000000)⟩, ⟨169, true, (112233/1000000)⟩, ⟨13, true, (13247/31250)⟩, ⟨234, true, (146623/1000000)⟩, ⟨469, true, (242359/500000)⟩, ⟨349, true, (540741/1000000)⟩, ⟨479, false, (6381/25000)⟩, ⟨249, true, (156087/200000)⟩, ⟨247, false, (257127/500000)⟩, ⟨245, true, (220669/500000)⟩, ⟨14, true, (529547/1000000)⟩, ⟨34, true, (189779/500000)⟩, ⟨24, true, (80621/250000)⟩, ⟨257, true, (10281/62500)⟩, ⟨279, true, (198957/1000000)⟩, ⟨46, true, (13629/100000)⟩, ⟨47, true, (57609/250000)⟩, ⟨479, true, (10077/62500)⟩, ⟨129, true, (110239/1000000)⟩, ⟨569, true, (181623/500000)⟩, ⟨146, true, (56037/125000)⟩, ⟨124, true, (153171/200000)⟩, ⟨127, true, (252609/1000000)⟩, ⟨27, true, (148587/1000000)⟩, ⟨17, true, (206111/1000000)⟩, ⟨349, false, (2003318499/2500000000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 27, 30, 31, 32, 36, 41, 42, 44, 47, 49, 50, 62, 63, 64, 65, 66, 67, 68, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [15, 3, 4, 50, 19, 30], ⟨26, true, (95677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 4, 5, 51, 56, 18, 32], ⟨16, true, (103299/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [17, 5, 6, 52, 30, 31], ⟨126, true, (3267/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [18, 6, 7, 53, 17, 24], ⟨269, true, (3164/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [19, 7, 8, 54, 40, 4], ⟨146, false, (558861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [20, 8, 9, 55, 40, 18], ⟨469, false, (57589/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [41, 17, 2, 56, 41], ⟨269, false, (11869/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [42, 31, 28, 12, 42], ⟨279, false, (285411/1000000)⟩⟩]
def state75 : List Endpoint := [⟨279, false, (285411/1000000)⟩, ⟨269, false, (11869/40000)⟩, ⟨469, false, (57589/100000)⟩, ⟨146, false, (558861/1000000)⟩, ⟨269, true, (3164/15625)⟩, ⟨126, true, (3267/15625)⟩, ⟨16, true, (103299/500000)⟩, ⟨26, true, (95677/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [43, 32, 29, 13, 18, 20], ⟨347, true, (291579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 33, 55, 0, 18, 26, 62], ⟨17, true, (52561/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 34, 56, 1, 57, 37, 18], ⟨167, true, (141233/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 0, 14, 53, 30, 66, 10], ⟨27, true, (151439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 1, 15, 54, 55, 53, 38], ⟨579, true, (137971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 15, 37, 16, 41, 10, 38], ⟨127, true, (261763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [8, 16, 38, 17, 28, 10], ⟨279, true, (204121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [9, 17, 39, 18, 9], ⟨467, false, (305869/1000000)⟩⟩]
def state76 : List Endpoint := [⟨467, false, (305869/1000000)⟩, ⟨279, true, (204121/1000000)⟩, ⟨127, true, (261763/1000000)⟩, ⟨579, true, (137971/1000000)⟩, ⟨27, true, (151439/1000000)⟩, ⟨167, true, (141233/1000000)⟩, ⟨17, true, (52561/250000)⟩, ⟨347, true, (291579/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 104, [15, 38, 66], ⟨24, true, (324967/1000000)⟩⟩, ⟨.polynomial 46, [40, 7, 59], ⟨14, true, (6671/12500)⟩⟩, ⟨.polynomial 48, [23, 4, 60], ⟨124, true, (782563/1000000)⟩⟩, ⟨.polynomial 86, [54, 4, 43], ⟨247, false, (50909/100000)⟩⟩, ⟨.polynomial 50, [40, 5, 7], ⟨259, true, (126647/250000)⟩⟩, ⟨.polynomial 91, [24, 45, 23], ⟨469, true, (492481/1000000)⟩⟩, ⟨.polynomial 53, [28, 9, 24], ⟨569, true, (366677/1000000)⟩⟩, ⟨.polynomial 101, [6, 27, 11, 73, 3], ⟨26, true, (12213/125000)⟩⟩]
def state77 : List Endpoint := [⟨26, true, (12213/125000)⟩, ⟨569, true, (366677/1000000)⟩, ⟨469, true, (492481/1000000)⟩, ⟨259, true, (126647/250000)⟩, ⟨247, false, (50909/100000)⟩, ⟨124, true, (782563/1000000)⟩, ⟨14, true, (6671/12500)⟩, ⟨24, true, (324967/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨26, true, (12213/125000)⟩, ⟨569, true, (366677/1000000)⟩, ⟨469, true, (492481/1000000)⟩, ⟨259, true, (126647/250000)⟩, ⟨247, false, (50909/100000)⟩, ⟨124, true, (782563/1000000)⟩, ⟨14, true, (6671/12500)⟩, ⟨24, true, (324967/1000000)⟩, ⟨467, false, (305869/1000000)⟩, ⟨279, true, (204121/1000000)⟩, ⟨127, true, (261763/1000000)⟩, ⟨579, true, (137971/1000000)⟩, ⟨17, true, (52561/250000)⟩, ⟨279, false, (285411/1000000)⟩, ⟨269, false, (11869/40000)⟩, ⟨469, false, (57589/100000)⟩, ⟨146, false, (558861/1000000)⟩, ⟨16, true, (103299/500000)⟩, ⟨127, false, (173033/500000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨267, true, (109723/1000000)⟩, ⟨247, true, (2139/5000)⟩, ⟨468, true, (111933/1000000)⟩, ⟨169, true, (112233/1000000)⟩, ⟨245, true, (220669/500000)⟩, ⟨34, true, (189779/500000)⟩, ⟨345, false, (409863/1000000)⟩, ⟨128, false, (9166708848731/11000000000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (146015728599/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 22, 25, 26, 28, 29, 31, 32, 40, 42, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 56, [5, 20, 42, 10, 4], ⟨126, true, (108241/500000)⟩⟩, ⟨.polynomial 88, [8, 38, 7, 25, 30], ⟨45, true, (81611/250000)⟩⟩, ⟨.polynomial 89, [27, 38, 0, 42, 28], ⟨48, true, (32039/200000)⟩⟩, ⟨.polynomial 93, [45, 4, 44, 5, 17], ⟨456, true, (134639/500000)⟩⟩, ⟨.polynomial 105, [46, 23, 24, 6, 12], ⟨269, true, (104871/500000)⟩⟩, ⟨.polynomial 59, [26, 38, 14, 39, 23], ⟨479, true, (169819/1000000)⟩⟩, ⟨.polynomial 106, [27, 25, 26, 0, 14], ⟨279, true, (106537/500000)⟩⟩, ⟨.polynomial 106, [28, 26, 27, 1, 20], ⟨467, true, (228347/1000000)⟩⟩]
def state78 : List Endpoint := [⟨467, true, (228347/1000000)⟩, ⟨279, true, (106537/500000)⟩, ⟨479, true, (169819/1000000)⟩, ⟨269, true, (104871/500000)⟩, ⟨456, true, (134639/500000)⟩, ⟨48, true, (32039/200000)⟩, ⟨45, true, (81611/250000)⟩, ⟨126, true, (108241/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 16, [30, 54, 52, 13, 5, 7, 35], ⟨46, true, (442/3125)⟩⟩, ⟨.polynomial 64, [33, 42, 44, 19, 12, 43, 37], ⟨157, true, (64327/500000)⟩⟩, ⟨.polynomial 107, [15, 29, 44, 5, 31, 33, 25], ⟨127, true, (132537/500000)⟩⟩, ⟨.polynomial 108, [17, 30, 28, 5, 2, 44, 27], ⟨79, true, (95101/500000)⟩⟩, ⟨.polynomial 25, [12, 3, 54], ⟨24, true, (20759/62500)⟩⟩, ⟨.polynomial 32, [55, 54, 9], ⟨245, true, (227639/500000)⟩⟩, ⟨.polynomial 109, [56, 34, 6], ⟨247, true, (43107/100000)⟩⟩, ⟨.polynomial 76, [43, 8, 9], ⟨247, false, (9831/20000)⟩⟩]
def state79 : List Endpoint := [⟨247, false, (9831/20000)⟩, ⟨247, true, (43107/100000)⟩, ⟨245, true, (227639/500000)⟩, ⟨24, true, (20759/62500)⟩, ⟨79, true, (95101/500000)⟩, ⟨127, true, (132537/500000)⟩, ⟨157, true, (64327/500000)⟩, ⟨46, true, (442/3125)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨247, false, (9831/20000)⟩, ⟨247, true, (43107/100000)⟩, ⟨245, true, (227639/500000)⟩, ⟨24, true, (20759/62500)⟩, ⟨79, true, (95101/500000)⟩, ⟨127, true, (132537/500000)⟩, ⟨157, true, (64327/500000)⟩, ⟨46, true, (442/3125)⟩, ⟨467, true, (228347/1000000)⟩, ⟨279, true, (106537/500000)⟩, ⟨479, true, (169819/1000000)⟩, ⟨456, true, (134639/500000)⟩, ⟨126, true, (108241/500000)⟩, ⟨26, true, (12213/125000)⟩, ⟨579, true, (137971/1000000)⟩, ⟨17, true, (52561/250000)⟩, ⟨679, true, (108789/1000000)⟩, ⟨249, false, (874443/1000000)⟩, ⟨124, false, (866865681061/1000000000000)⟩, ⟨123, false, (624093630861/1000000000000)⟩, ⟨59, false, (624093630861/1000000000000)⟩, ⟨15, false, (15603089457/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 27, 28, 35, 44, 45, 46, 47, 48, 49, 50, 54, 55, 57, 58, 59, 61] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 76, [1, 9, 10], ⟨249, true, (813963/1000000)⟩⟩, ⟨.polynomial 76, [2, 18, 10], ⟨479, false, (230299/1000000)⟩⟩, ⟨.polynomial 36, [10, 12, 18], ⟨469, true, (101391/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [24, 9, 18, 32, 16, 29, 15], ⟨267, true, (112369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [24, 18, 8, 33, 7, 6, 3], ⟨247, true, (441469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [25, 19, 9, 34, 12, 16, 2], ⟨467, true, (58717/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [25, 31, 18, 34, 15, 30, 28], ⟨679, true, (27723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [25, 30, 12, 2, 25], ⟨127, false, (332397/1000000)⟩⟩]
def state80 : List Endpoint := [⟨127, false, (332397/1000000)⟩, ⟨679, true, (27723/250000)⟩, ⟨467, true, (58717/250000)⟩, ⟨247, true, (441469/1000000)⟩, ⟨267, true, (112369/1000000)⟩, ⟨469, true, (101391/200000)⟩, ⟨479, false, (230299/1000000)⟩, ⟨249, true, (813963/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [8, 2, 4, 35, 7, 17], ⟨269, true, (113193/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [9, 3, 5, 36, 26, 7], ⟨469, false, (276337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [10, 4, 6, 37, 2, 33], ⟨167, false, (172263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [28, 8, 2, 38, 28], ⟨246, false, (70551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [29, 22, 21, 7, 29], ⟨279, false, (52631/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [3, 6, 23, 7, 1, 30], ⟨247, false, (236829/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [4, 7, 24, 8, 13, 5], ⟨279, true, (232879/1000000)⟩⟩, ⟨.polynomial 110, [1, 42, 11], ⟨467, false, (268289/1000000)⟩⟩]
def state81 : List Endpoint := [⟨467, false, (268289/1000000)⟩, ⟨279, true, (232879/1000000)⟩, ⟨247, false, (236829/500000)⟩, ⟨279, false, (52631/200000)⟩, ⟨246, false, (70551/500000)⟩, ⟨167, false, (172263/1000000)⟩, ⟨469, false, (276337/500000)⟩, ⟨269, true, (113193/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨467, false, (268289/1000000)⟩, ⟨279, true, (232879/1000000)⟩, ⟨279, false, (52631/200000)⟩, ⟨167, false, (172263/1000000)⟩, ⟨127, false, (332397/1000000)⟩, ⟨679, true, (27723/250000)⟩, ⟨247, true, (441469/1000000)⟩, ⟨267, true, (112369/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 3, 5, 8, 9, 11, 12, 38, 39] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 59, [6, 8, 1, 9, 4], ⟨479, true, (188673/1000000)⟩⟩, ⟨.polynomial 106, [7, 6, 8, 0, 3], ⟨467, true, (266597/1000000)⟩⟩, ⟨.polynomial 106, [4, 2, 8, 7, 9], ⟨479, false, (48159/250000)⟩⟩, ⟨.polynomial 111, [12, 8, 1, 11, 6], ⟨479, true, (40759/200000)⟩⟩]
def state82 : List Endpoint := [⟨479, true, (40759/200000)⟩, ⟨479, false, (48159/250000)⟩, ⟨467, true, (266597/1000000)⟩, ⟨479, true, (188673/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact false_of_endpoints (index := areaIndex (4,7,9))
    (l := 0) (u := 1) (low := (40759/200000)) (high := (48159/250000))
    hstate82 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmppmp
