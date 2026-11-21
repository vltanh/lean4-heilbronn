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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmppmpmp

/-! The scalar contradiction of the BC/FS route Rmmppmppmpmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmpl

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

def splitBox : Box := [((32179/250000),(90257/200000)), ((25047/200000),(239453/500000)), ((266921/500000),(105957/125000)), ((425257/1000000),(100639/125000)), ((266917/500000),(105957/125000)), ((68589/125000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((416731/500000),1), ((48663/250000),(2118143/5500000)), ((25047/200000),(59901/125000)), ((809619/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-91535366837/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1885430553/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-622555784369/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-99850257063/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-44611497281/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-203273805989/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-473166247/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-139313182409/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12922924107/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3428113521/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((18105617403/500000000000))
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

def seeds : List Endpoint := [⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨349, false, (99391549873/125000000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (2287789317071/5500000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (4103065929/31250000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11548654553/62500000000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (13898384287/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((13898384287/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (3429357056801/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3429357056801/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (3364568147429/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((3364568147429/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (320485743143/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((320485743143/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (105957/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((105957/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (99391549873/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((99391549873/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (7283819389/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7283819389/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (174953/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((174953/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (162076798673/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((162076798673/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (174953/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((174953/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (629421577407/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((629421577407/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (722421/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((722421/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (10787831313/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((10787831313/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (742551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((742551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (157358464641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((157358464641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (78678476307/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((78678476307/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (166829337573/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((166829337573/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (2287789317071/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((2287789317071/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (78678476307/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((78678476307/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (105957/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((105957/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (88599687827/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((88599687827/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (310367436631/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((310367436631/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (100874815601/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-100874815601/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (4103065929/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-4103065929/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66729378733/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66729378733/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11548654553/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11548654553/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (11101615713/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-11101615713/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (19043/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-19043/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (169350458053/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-169350458053/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (13345959743/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-13345959743/25000000000))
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
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 1 8
def clause : Clause := [[(-1,[13, 789]), (1,[138, 79]), (-1,[18, 379]), (-1,[38, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (1,[357, 89]), (-1,[57, 389]), (-1,[37, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (8,7,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    signed_clause hs C78.terms (by
      have h := p.upper_area.1
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 66, 60], ⟨368, false, (114981/500000)⟩⟩, ⟨.polynomial 1, [56, 54, 39], ⟨245, true, (158649/500000)⟩⟩, ⟨.polynomial 2, [48, 43, 33], ⟨349, true, (185389/500000)⟩⟩, ⟨.polynomial 3, [70, 65, 68, 67, 23], ⟨18, true, (50797/200000)⟩⟩, ⟨.polynomial 4, [72, 64, 70, 66, 22], ⟨56, true, (229501/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 71, 1, 23], ⟨16, true, (119163/1000000)⟩⟩, ⟨.polynomial 6, [77, 55, 75, 57, 14], ⟨29, true, (111661/1000000)⟩⟩, ⟨.polynomial 7, [62, 59, 61, 60, 17], ⟨269, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (131143/1000000)⟩, ⟨29, true, (111661/1000000)⟩, ⟨16, true, (119163/1000000)⟩, ⟨56, true, (229501/1000000)⟩, ⟨18, true, (50797/200000)⟩, ⟨349, true, (185389/500000)⟩, ⟨245, true, (158649/500000)⟩, ⟨368, false, (114981/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 51, 74, 52, 27], ⟨356, true, (19719/125000)⟩⟩, ⟨.polynomial 9, [68, 54, 66, 56, 11], ⟨234, true, (27481/250000)⟩⟩, ⟨.polynomial 10, [0, 40, 64, 55, 15], ⟨248, true, (23507/250000)⟩⟩, ⟨.polynomial 11, [0, 47, 65, 48, 21], ⟨489, true, (26553/250000)⟩⟩, ⟨.polynomial 12, [59, 49, 57, 51, 18], ⟨148, true, (144251/1000000)⟩⟩, ⟨.polynomial 13, [81, 42, 76, 57, 29], ⟨357, true, (19719/125000)⟩⟩, ⟨.polynomial 14, [77, 42, 76, 43, 30], ⟨578, true, (126989/1000000)⟩⟩, ⟨.polynomial 15, [80, 52, 77, 60, 18], ⟨48, true, (76973/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (76973/500000)⟩, ⟨578, true, (126989/1000000)⟩, ⟨357, true, (19719/125000)⟩, ⟨148, true, (144251/1000000)⟩, ⟨489, true, (26553/250000)⟩, ⟨248, true, (23507/250000)⟩, ⟨234, true, (27481/250000)⟩, ⟨356, true, (19719/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 4, 65, 61, 17], ⟨248, true, (59677/500000)⟩⟩, ⟨.polynomial 17, [10, 51, 78, 71, 34], ⟨129, true, (57361/500000)⟩⟩, ⟨.polynomial 18, [74, 41, 67, 59, 19], ⟨279, true, (72563/500000)⟩⟩, ⟨.polynomial 19, [42, 87, 59, 82, 60, 81, 34], ⟨378, true, (192889/1000000)⟩⟩, ⟨.polynomial 20, [0, 81, 43, 87, 61, 16, 21], ⟨17, true, (54133/500000)⟩⟩, ⟨.polynomial 21, [11, 81, 76, 86, 79, 5, 42], ⟨346, true, (56983/500000)⟩⟩, ⟨.polynomial 22, [20, 82, 75, 6, 77, 84, 43], ⟨456, true, (101177/500000)⟩⟩, ⟨.polynomial 23, [18, 6, 83, 21, 85, 78, 45], ⟨568, true, (165477/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (165477/1000000)⟩, ⟨456, true, (101177/500000)⟩, ⟨346, true, (56983/500000)⟩, ⟨17, true, (54133/500000)⟩, ⟨378, true, (192889/1000000)⟩, ⟨279, true, (72563/500000)⟩, ⟨129, true, (57361/500000)⟩, ⟨248, true, (59677/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 94, 88, 82, 91, 77, 44], ⟨126, true, (119789/1000000)⟩⟩, ⟨.polynomial 25, [58, 18, 85, 79, 9, 17, 32], ⟨46, true, (27183/250000)⟩⟩, ⟨.polynomial 26, [61, 75, 58, 8, 13, 7, 35], ⟨178, true, (10991/100000)⟩⟩, ⟨.polynomial 27, [51, 85, 76, 70, 9, 69, 35], ⟨369, true, (124827/1000000)⟩⟩, ⟨.polynomial 28, [97, 54, 77, 91, 21, 13, 41], ⟨257, true, (121281/1000000)⟩⟩, ⟨.polynomial 29, [96, 52, 25, 70, 94, 54, 31], ⟨79, true, (61721/500000)⟩⟩, ⟨.polynomial 30, [100, 4, 85], ⟨24, true, (73683/250000)⟩⟩, ⟨.polynomial 31, [97, 5, 9], ⟨34, true, (157849/500000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (157849/500000)⟩, ⟨24, true, (73683/250000)⟩, ⟨79, true, (61721/500000)⟩, ⟨257, true, (121281/1000000)⟩, ⟨369, true, (124827/1000000)⟩, ⟨178, true, (10991/100000)⟩, ⟨46, true, (27183/250000)⟩, ⟨126, true, (119789/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 26, 75], ⟨13, true, (305163/1000000)⟩⟩, ⟨.polynomial 33, [96, 12, 62], ⟨15, true, (147133/500000)⟩⟩, ⟨.polynomial 34, [92, 87, 25], ⟨235, true, (42969/125000)⟩⟩, ⟨.polynomial 35, [93, 27, 7], ⟨239, true, (34897/100000)⟩⟩, ⟨.polynomial 36, [91, 89, 13], ⟨245, true, (194177/500000)⟩⟩, ⟨.polynomial 37, [90, 87, 13], ⟨258, true, (351477/1000000)⟩⟩, ⟨.polynomial 38, [9, 19, 64], ⟨259, true, (359407/1000000)⟩⟩, ⟨.polynomial 39, [25, 80, 65], ⟨359, true, (42969/125000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (42969/125000)⟩, ⟨259, true, (359407/1000000)⟩, ⟨258, true, (351477/1000000)⟩, ⟨245, true, (194177/500000)⟩, ⟨239, true, (34897/100000)⟩, ⟨235, true, (42969/125000)⟩, ⟨15, true, (147133/500000)⟩, ⟨13, true, (305163/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [20, 81, 63], ⟨389, true, (378889/1000000)⟩⟩, ⟨.polynomial 41, [14, 66, 64], ⟨189, true, (29591/100000)⟩⟩, ⟨.polynomial 42, [7, 52], ⟨234, true, (22379/200000)⟩⟩, ⟨.polynomial 43, [3, 44], ⟨589, true, (67117/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 99, 18, 114, 109, 101, 89], ⟨368, true, (60433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 88, 39, 111, 29, 90, 32], ⟨468, true, (109577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [64, 1, 106, 112, 109, 32, 31], ⟨567, true, (28769/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 76, 26, 110, 31, 84, 34], ⟨478, true, (109577/1000000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (109577/1000000)⟩, ⟨567, true, (28769/250000)⟩, ⟨468, true, (109577/1000000)⟩, ⟨368, true, (60433/500000)⟩, ⟨589, true, (67117/500000)⟩, ⟨234, true, (22379/200000)⟩, ⟨189, true, (29591/100000)⟩, ⟨389, true, (378889/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨478, true, (109577/1000000)⟩, ⟨567, true, (28769/250000)⟩, ⟨468, true, (109577/1000000)⟩, ⟨589, true, (67117/500000)⟩, ⟨234, true, (22379/200000)⟩, ⟨189, true, (29591/100000)⟩, ⟨389, true, (378889/1000000)⟩, ⟨259, true, (359407/1000000)⟩, ⟨258, true, (351477/1000000)⟩, ⟨245, true, (194177/500000)⟩, ⟨239, true, (34897/100000)⟩, ⟨15, true, (147133/500000)⟩, ⟨13, true, (305163/1000000)⟩, ⟨34, true, (157849/500000)⟩, ⟨24, true, (73683/250000)⟩, ⟨79, true, (61721/500000)⟩, ⟨369, true, (124827/1000000)⟩, ⟨126, true, (119789/1000000)⟩, ⟨346, true, (56983/500000)⟩, ⟨279, true, (72563/500000)⟩, ⟨129, true, (57361/500000)⟩, ⟨248, true, (59677/500000)⟩, ⟨356, true, (19719/125000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨18, true, (50797/200000)⟩, ⟨349, true, (185389/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 23, 26, 29, 30, 31, 39, 40, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 73, 74, 75, 76, 77, 79, 82, 83, 84, 85, 87, 89, 91, 92, 93, 95, 96, 97, 101, 102, 103, 105, 106, 108, 109, 110, 111, 114, 116, 117, 118, 119, 120] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 49, 15, 74, 14, 9, 67], ⟨247, true, (74417/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [42, 50, 16, 75, 79, 67, 24], ⟨267, true, (19727/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [43, 51, 17, 76, 79, 10, 67], ⟨278, true, (35453/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [41, 25, 69, 73, 82, 15, 14], ⟨16, true, (73111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 64, 21, 74, 13, 68, 62], ⟨456, true, (205929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 65, 22, 75, 72, 30, 59], ⟨469, true, (71557/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 66, 23, 76, 25, 65, 54], ⟨679, true, (100701/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [44, 67, 24, 77, 72, 13, 12], ⟨689, true, (370521/1000000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (370521/1000000)⟩, ⟨679, true, (100701/1000000)⟩, ⟨469, true, (71557/200000)⟩, ⟨456, true, (205929/1000000)⟩, ⟨16, true, (73111/500000)⟩, ⟨278, true, (35453/100000)⟩, ⟨267, true, (19727/200000)⟩, ⟨247, true, (74417/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [44, 3, 74, 76, 75, 15], ⟨269, true, (7099/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [44, 3, 0, 77, 30, 74], ⟨268, true, (46577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 4, 1, 78, 79, 72, 16], ⟨368, true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 64, 30, 10, 80, 73, 17], ⟨378, true, (53651/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [45, 4, 3, 2, 21, 69, 68], ⟨456, true, (109051/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 60, 32, 10, 22, 70, 69], ⟨457, true, (311/2500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [42, 61, 73, 2, 26, 38, 86], ⟨17, true, (9291/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [43, 62, 74, 3, 19, 36, 50], ⟨247, false, (289663/500000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (289663/500000)⟩, ⟨17, true, (9291/62500)⟩, ⟨457, true, (311/2500)⟩, ⟨456, true, (109051/500000)⟩, ⟨378, true, (53651/250000)⟩, ⟨368, true, (61697/500000)⟩, ⟨268, true, (46577/500000)⟩, ⟨269, true, (7099/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 63, 75, 4, 26, 81], ⟨279, true, (77781/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 69, 72, 3, 30, 93, 29], ⟨37, true, (345179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 70, 73, 4, 36, 40, 78], ⟨367, true, (107339/1000000)⟩⟩, ⟨.polynomial 44, [17, 12], ⟨249, true, (353093/500000)⟩⟩, ⟨.polynomial 45, [18, 13], ⟨289, true, (353093/500000)⟩⟩, ⟨.polynomial 46, [99, 92, 11], ⟨28, true, (139577/500000)⟩⟩, ⟨.polynomial 47, [97, 18, 82], ⟨13, true, (166111/500000)⟩⟩, ⟨.polynomial 0, [98, 94, 12], ⟨38, true, (154697/500000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (154697/500000)⟩, ⟨13, true, (166111/500000)⟩, ⟨28, true, (139577/500000)⟩, ⟨289, true, (353093/500000)⟩, ⟨249, true, (353093/500000)⟩, ⟨367, true, (107339/1000000)⟩, ⟨37, true, (345179/1000000)⟩, ⟨279, true, (77781/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [98, 9, 76], ⟨15, true, (5229/15625)⟩⟩, ⟨.polynomial 49, [95, 23, 6], ⟨237, true, (149487/500000)⟩⟩, ⟨.polynomial 50, [96, 17, 42], ⟨239, true, (359807/1000000)⟩⟩, ⟨.polynomial 1, [95, 93, 14], ⟨245, true, (202051/500000)⟩⟩, ⟨.polynomial 51, [16, 87, 75], ⟨389, true, (100151/250000)⟩⟩, ⟨.polynomial 52, [15, 84, 81], ⟨145, true, (194/625)⟩⟩, ⟨.polynomial 53, [31, 79, 23], ⟨569, true, (308777/1000000)⟩⟩, ⟨.polynomial 3, [8, 104, 7, 6, 76], ⟨18, true, (63047/200000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (63047/200000)⟩, ⟨569, true, (308777/1000000)⟩, ⟨145, true, (194/625)⟩, ⟨389, true, (100151/250000)⟩, ⟨245, true, (202051/500000)⟩, ⟨239, true, (359807/1000000)⟩, ⟨237, true, (149487/500000)⟩, ⟨15, true, (5229/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨18, true, (63047/200000)⟩, ⟨569, true, (308777/1000000)⟩, ⟨145, true, (194/625)⟩, ⟨389, true, (100151/250000)⟩, ⟨245, true, (202051/500000)⟩, ⟨239, true, (359807/1000000)⟩, ⟨237, true, (149487/500000)⟩, ⟨15, true, (5229/15625)⟩, ⟨38, true, (154697/500000)⟩, ⟨13, true, (166111/500000)⟩, ⟨28, true, (139577/500000)⟩, ⟨289, true, (353093/500000)⟩, ⟨249, true, (353093/500000)⟩, ⟨37, true, (345179/1000000)⟩, ⟨279, true, (77781/500000)⟩, ⟨247, false, (289663/500000)⟩, ⟨17, true, (9291/62500)⟩, ⟨457, true, (311/2500)⟩, ⟨368, true, (61697/500000)⟩, ⟨689, true, (370521/1000000)⟩, ⟨16, true, (73111/500000)⟩, ⟨267, true, (19727/200000)⟩, ⟨247, true, (74417/200000)⟩, ⟨478, true, (109577/1000000)⟩, ⟨468, true, (109577/1000000)⟩, ⟨589, true, (67117/500000)⟩, ⟨189, true, (29591/100000)⟩, ⟨24, true, (73683/250000)⟩, ⟨369, true, (124827/1000000)⟩, ⟨129, true, (57361/500000)⟩, ⟨248, true, (59677/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 24, 28, 30, 31, 32, 34, 35, 37, 46, 48, 52, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [79, 11, 10, 29, 39], ⟨29, true, (1507/12500)⟩⟩, ⟨.polynomial 54, [70, 15, 13, 22, 16], ⟨269, true, (72603/500000)⟩⟩, ⟨.polynomial 55, [71, 13, 32, 0, 42], ⟨268, true, (94889/1000000)⟩⟩, ⟨.polynomial 11, [33, 63, 15, 64, 44], ⟨489, true, (27817/250000)⟩⟩, ⟨.polynomial 12, [70, 65, 69, 6, 41], ⟨148, true, (37629/250000)⟩⟩, ⟨.polynomial 15, [13, 66, 79, 70, 40], ⟨48, true, (16001/100000)⟩⟩, ⟨.polynomial 16, [76, 2, 17, 71, 39], ⟨248, true, (4877/40000)⟩⟩, ⟨.polynomial 17, [6, 65, 80, 19, 55], ⟨129, true, (119057/1000000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (119057/1000000)⟩, ⟨248, true, (4877/40000)⟩, ⟨48, true, (16001/100000)⟩, ⟨148, true, (37629/250000)⟩, ⟨489, true, (27817/250000)⟩, ⟨268, true, (94889/1000000)⟩, ⟨269, true, (72603/500000)⟩, ⟨29, true, (1507/12500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [13, 60, 19, 70, 41], ⟨279, true, (39749/250000)⟩⟩, ⟨.polynomial 56, [21, 61, 0, 5, 47], ⟨479, true, (95301/1000000)⟩⟩, ⟨.polynomial 57, [77, 26, 12, 23, 76, 85, 46], ⟨47, true, (201837/1000000)⟩⟩, ⟨.polynomial 22, [15, 83, 79, 5, 80, 85, 62], ⟨456, true, (4437/20000)⟩⟩, ⟨.polynomial 58, [31, 16, 37, 81, 13, 5, 52], ⟨568, true, (28559/125000)⟩⟩, ⟨.polynomial 24, [77, 91, 20, 84, 22, 81, 63], ⟨126, true, (26347/200000)⟩⟩, ⟨.polynomial 25, [38, 13, 86, 26, 8, 12, 52], ⟨46, true, (5837/50000)⟩⟩, ⟨.polynomial 26, [74, 26, 38, 7, 10, 6, 55], ⟨178, true, (29337/250000)⟩⟩]
def state11 : List Endpoint := [⟨178, true, (29337/250000)⟩, ⟨46, true, (5837/50000)⟩, ⟨126, true, (26347/200000)⟩, ⟨568, true, (28559/125000)⟩, ⟨456, true, (4437/20000)⟩, ⟨47, true, (201837/1000000)⟩, ⟨479, true, (95301/1000000)⟩, ⟨279, true, (39749/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [23, 34, 72, 92, 90, 79, 61], ⟨356, true, (32651/200000)⟩⟩, ⟨.polynomial 60, [10, 45, 13, 88, 29, 35, 55], ⟨346, true, (64421/500000)⟩⟩, ⟨.polynomial 27, [44, 89, 29, 81, 10, 36, 57], ⟨369, true, (133129/1000000)⟩⟩, ⟨.polynomial 61, [89, 9, 22, 41, 24, 42, 57], ⟨347, true, (225601/1000000)⟩⟩, ⟨.polynomial 62, [47, 74, 32, 95, 19, 37, 68], ⟨257, true, (129573/1000000)⟩⟩, ⟨.polynomial 29, [30, 73, 21, 83, 29, 74, 55], ⟨79, true, (29093/200000)⟩⟩, ⟨.polynomial 30, [100, 7, 91], ⟨24, true, (15137/50000)⟩⟩, ⟨.polynomial 63, [101, 95, 20], ⟨28, true, (280889/1000000)⟩⟩]
def state12 : List Endpoint := [⟨28, true, (280889/1000000)⟩, ⟨24, true, (15137/50000)⟩, ⟨79, true, (29093/200000)⟩, ⟨257, true, (129573/1000000)⟩, ⟨347, true, (225601/1000000)⟩, ⟨369, true, (133129/1000000)⟩, ⟨346, true, (64421/500000)⟩, ⟨356, true, (32651/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [100, 9, 6], ⟨34, true, (169291/500000)⟩⟩, ⟨.polynomial 35, [96, 23, 6], ⟨239, true, (74267/200000)⟩⟩, ⟨.polynomial 36, [95, 94, 14], ⟨245, true, (8157/20000)⟩⟩, ⟨.polynomial 37, [95, 24, 14], ⟨258, true, (416361/1000000)⟩⟩, ⟨.polynomial 64, [8, 90, 18], ⟨349, true, (206951/500000)⟩⟩, ⟨.polynomial 65, [88, 19, 82], ⟨149, true, (281301/1000000)⟩⟩, ⟨.polynomial 41, [14, 83, 82], ⟨189, true, (75837/250000)⟩⟩, ⟨.polynomial 66, [37, 46], ⟨234, true, (2026/15625)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (2026/15625)⟩, ⟨189, true, (75837/250000)⟩, ⟨149, true, (281301/1000000)⟩, ⟨349, true, (206951/500000)⟩, ⟨258, true, (416361/1000000)⟩, ⟨245, true, (8157/20000)⟩, ⟨239, true, (74267/200000)⟩, ⟨34, true, (169291/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [39], ⟨13, true, (5229/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 30, 105, 111, 22, 55, 56], ⟨467, true, (184447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 97, 54, 110, 28, 99, 29], ⟨468, true, (111399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [82, 92, 51, 110, 29, 96, 30], ⟨478, true, (111399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [82, 90, 14, 111, 13, 9, 48], ⟨247, true, (386641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [83, 91, 15, 112, 115, 105, 35], ⟨267, true, (100713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [84, 92, 16, 113, 14, 10, 49], ⟨278, true, (75007/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [82, 22, 107, 110, 118, 6, 46], ⟨16, true, (77609/500000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (77609/500000)⟩, ⟨278, true, (75007/200000)⟩, ⟨267, true, (100713/1000000)⟩, ⟨247, true, (386641/1000000)⟩, ⟨478, true, (111399/1000000)⟩, ⟨468, true, (111399/1000000)⟩, ⟨467, true, (184447/1000000)⟩, ⟨13, true, (5229/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨16, true, (77609/500000)⟩, ⟨278, true, (75007/200000)⟩, ⟨267, true, (100713/1000000)⟩, ⟨247, true, (386641/1000000)⟩, ⟨478, true, (111399/1000000)⟩, ⟨468, true, (111399/1000000)⟩, ⟨467, true, (184447/1000000)⟩, ⟨13, true, (5229/15625)⟩, ⟨234, true, (2026/15625)⟩, ⟨189, true, (75837/250000)⟩, ⟨149, true, (281301/1000000)⟩, ⟨349, true, (206951/500000)⟩, ⟨245, true, (8157/20000)⟩, ⟨239, true, (74267/200000)⟩, ⟨34, true, (169291/500000)⟩, ⟨24, true, (15137/50000)⟩, ⟨257, true, (129573/1000000)⟩, ⟨369, true, (133129/1000000)⟩, ⟨346, true, (64421/500000)⟩, ⟨356, true, (32651/200000)⟩, ⟨126, true, (26347/200000)⟩, ⟨479, true, (95301/1000000)⟩, ⟨279, true, (39749/250000)⟩, ⟨129, true, (119057/1000000)⟩, ⟨248, true, (4877/40000)⟩, ⟨18, true, (63047/200000)⟩, ⟨389, true, (100151/250000)⟩, ⟨289, true, (353093/500000)⟩, ⟨249, true, (353093/500000)⟩, ⟨247, false, (289663/500000)⟩, ⟨589, true, (67117/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 30, 31, 32, 33, 40, 43, 51, 52, 55, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 62, 20, 70, 28, 11, 10], ⟨469, true, (46479/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 63, 21, 71, 23, 62, 54], ⟨679, true, (102751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [44, 64, 22, 72, 29, 28, 11], ⟨689, true, (47903/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [32, 9, 5, 71, 31, 25], ⟨269, true, (14829/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [44, 3, 0, 72, 28, 31], ⟨268, true, (47873/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 4, 1, 73, 74, 69, 31], ⟨368, true, (62851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 27, 28, 9, 75, 70, 32], ⟨378, true, (228959/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [45, 4, 3, 2, 19, 67, 66], ⟨456, true, (230931/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (230931/1000000)⟩, ⟨378, true, (228959/1000000)⟩, ⟨368, true, (62851/500000)⟩, ⟨268, true, (47873/500000)⟩, ⟨269, true, (14829/100000)⟩, ⟨689, true, (47903/125000)⟩, ⟨679, true, (102751/1000000)⟩, ⟨469, true, (46479/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 60, 30, 9, 20, 68, 67], ⟨457, true, (126473/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [42, 61, 70, 2, 16, 34, 81], ⟨17, true, (16219/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [43, 62, 71, 3, 18, 34, 50], ⟨247, false, (144073/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 63, 72, 4, 24, 38], ⟨279, true, (32143/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 69, 70, 3, 26, 88, 19], ⟨37, true, (368633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 70, 71, 4, 31, 32, 75], ⟨367, true, (27687/250000)⟩⟩, ⟨.polynomial 44, [16, 12], ⟨249, true, (355157/500000)⟩⟩, ⟨.polynomial 45, [17, 13], ⟨289, true, (355157/500000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (355157/500000)⟩, ⟨249, true, (355157/500000)⟩, ⟨367, true, (27687/250000)⟩, ⟨37, true, (368633/1000000)⟩, ⟨279, true, (32143/200000)⟩, ⟨247, false, (144073/250000)⟩, ⟨17, true, (16219/100000)⟩, ⟨457, true, (126473/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [93, 87, 11], ⟨28, true, (140873/500000)⟩⟩, ⟨.polynomial 47, [92, 17, 79], ⟨13, true, (170609/500000)⟩⟩, ⟨.polynomial 0, [93, 89, 12], ⟨38, true, (155851/500000)⟩⟩, ⟨.polynomial 48, [93, 9, 76], ⟨15, true, (34819/100000)⟩⟩, ⟨.polynomial 49, [90, 22, 6], ⟨237, true, (304461/1000000)⟩⟩, ⟨.polynomial 50, [91, 17, 38], ⟨239, true, (374419/1000000)⟩⟩, ⟨.polynomial 1, [90, 89, 14], ⟨245, true, (416931/1000000)⟩⟩, ⟨.polynomial 68, [39, 11, 77], ⟨259, true, (47911/125000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (47911/125000)⟩, ⟨245, true, (416931/1000000)⟩, ⟨239, true, (374419/1000000)⟩, ⟨237, true, (304461/1000000)⟩, ⟨15, true, (34819/100000)⟩, ⟨38, true, (155851/500000)⟩, ⟨13, true, (170609/500000)⟩, ⟨28, true, (140873/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [17, 85, 76], ⟨389, true, (414959/1000000)⟩⟩, ⟨.polynomial 52, [16, 83, 82], ⟨145, true, (312473/1000000)⟩⟩, ⟨.polynomial 3, [8, 99, 7, 6, 76], ⟨18, true, (20397/62500)⟩⟩, ⟨.polynomial 6, [105, 11, 10, 50, 66], ⟨29, true, (30727/250000)⟩⟩, ⟨.polynomial 54, [96, 16, 13, 30, 17], ⟨269, true, (15007/100000)⟩⟩, ⟨.polynomial 55, [97, 13, 53, 0, 69], ⟨268, true, (96433/1000000)⟩⟩, ⟨.polynomial 11, [54, 89, 15, 90, 71], ⟨489, true, (112171/1000000)⟩⟩, ⟨.polynomial 12, [96, 91, 95, 5, 68], ⟨148, true, (150929/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (150929/1000000)⟩, ⟨489, true, (112171/1000000)⟩, ⟨268, true, (96433/1000000)⟩, ⟨269, true, (15007/100000)⟩, ⟨29, true, (30727/250000)⟩, ⟨18, true, (20397/62500)⟩, ⟨145, true, (312473/1000000)⟩, ⟨389, true, (414959/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [13, 92, 105, 96, 67], ⟨48, true, (16047/100000)⟩⟩, ⟨.polynomial 16, [102, 2, 17, 97, 66], ⟨248, true, (30669/250000)⟩⟩, ⟨.polynomial 17, [6, 44, 106, 19, 82], ⟨129, true, (60321/500000)⟩⟩, ⟨.polynomial 18, [13, 87, 19, 96, 68], ⟨279, true, (161791/1000000)⟩⟩, ⟨.polynomial 56, [21, 88, 0, 5, 74], ⟨479, true, (48131/500000)⟩⟩, ⟨.polynomial 57, [103, 27, 11, 24, 102, 111, 73], ⟨47, true, (213759/1000000)⟩⟩, ⟨.polynomial 24, [101, 115, 18, 108, 20, 105, 88], ⟨126, true, (134207/1000000)⟩⟩, ⟨.polynomial 25, [44, 11, 110, 24, 6, 10, 77], ⟨46, true, (118697/1000000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (118697/1000000)⟩, ⟨126, true, (134207/1000000)⟩, ⟨47, true, (213759/1000000)⟩, ⟨479, true, (48131/500000)⟩, ⟨279, true, (161791/1000000)⟩, ⟨129, true, (60321/500000)⟩, ⟨248, true, (30669/250000)⟩, ⟨48, true, (16047/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨46, true, (118697/1000000)⟩, ⟨126, true, (134207/1000000)⟩, ⟨47, true, (213759/1000000)⟩, ⟨479, true, (48131/500000)⟩, ⟨279, true, (161791/1000000)⟩, ⟨129, true, (60321/500000)⟩, ⟨248, true, (30669/250000)⟩, ⟨48, true, (16047/100000)⟩, ⟨148, true, (150929/1000000)⟩, ⟨489, true, (112171/1000000)⟩, ⟨268, true, (96433/1000000)⟩, ⟨269, true, (15007/100000)⟩, ⟨29, true, (30727/250000)⟩, ⟨18, true, (20397/62500)⟩, ⟨389, true, (414959/1000000)⟩, ⟨259, true, (47911/125000)⟩, ⟨245, true, (416931/1000000)⟩, ⟨237, true, (304461/1000000)⟩, ⟨15, true, (34819/100000)⟩, ⟨38, true, (155851/500000)⟩, ⟨13, true, (170609/500000)⟩, ⟨289, true, (355157/500000)⟩, ⟨249, true, (355157/500000)⟩, ⟨37, true, (368633/1000000)⟩, ⟨247, false, (144073/250000)⟩, ⟨17, true, (16219/100000)⟩, ⟨457, true, (126473/1000000)⟩, ⟨368, true, (62851/500000)⟩, ⟨689, true, (47903/125000)⟩, ⟨679, true, (102751/1000000)⟩, ⟨16, true, (77609/500000)⟩, ⟨247, true, (386641/1000000)⟩, ⟨478, true, (111399/1000000)⟩, ⟨468, true, (111399/1000000)⟩, ⟨467, true, (184447/1000000)⟩, ⟨189, true, (75837/250000)⟩, ⟨24, true, (15137/50000)⟩, ⟨369, true, (133129/1000000)⟩, ⟨589, true, (67117/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 34, 37, 38, 40, 43, 44, 45, 46, 49, 55, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [66, 21, 32, 5, 8, 4, 48], ⟨178, true, (59397/500000)⟩⟩, ⟨.polynomial 59, [19, 28, 65, 84, 82, 71, 54], ⟨356, true, (83293/500000)⟩⟩, ⟨.polynomial 60, [8, 39, 11, 80, 24, 29, 48], ⟨346, true, (26533/200000)⟩⟩, ⟨.polynomial 27, [38, 81, 24, 73, 8, 30, 50], ⟨369, true, (135041/1000000)⟩⟩, ⟨.polynomial 62, [40, 66, 26, 86, 16, 30, 60], ⟨257, true, (131581/1000000)⟩⟩, ⟨.polynomial 69, [21, 33, 72, 15, 20, 38, 53], ⟨568, true, (48343/200000)⟩⟩, ⟨.polynomial 29, [26, 66, 19, 75, 25, 67, 48], ⟨79, true, (74437/500000)⟩⟩, ⟨.polynomial 70, [91, 67, 89, 21, 30, 45, 59], ⟨357, true, (159579/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (159579/1000000)⟩, ⟨79, true, (74437/500000)⟩, ⟨568, true, (48343/200000)⟩, ⟨257, true, (131581/1000000)⟩, ⟨369, true, (135041/1000000)⟩, ⟨346, true, (26533/200000)⟩, ⟨356, true, (83293/500000)⟩, ⟨178, true, (59397/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [93, 8, 84], ⟨24, true, (304697/1000000)⟩⟩, ⟨.polynomial 63, [94, 88, 19], ⟨28, true, (282433/1000000)⟩⟩, ⟨.polynomial 31, [93, 10, 7], ⟨34, true, (172181/500000)⟩⟩, ⟨.polynomial 35, [89, 22, 7], ⟨239, true, (378111/1000000)⟩⟩, ⟨.polynomial 37, [87, 22, 6], ⟨258, true, (107787/250000)⟩⟩, ⟨.polynomial 39, [5, 82, 75], ⟨359, true, (345579/1000000)⟩⟩, ⟨.polynomial 65, [80, 17, 75], ⟨149, true, (141131/500000)⟩⟩, ⟨.polynomial 71, [49, 18, 44], ⟨469, true, (19173/50000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (19173/50000)⟩, ⟨149, true, (141131/500000)⟩, ⟨359, true, (345579/1000000)⟩, ⟨258, true, (107787/250000)⟩, ⟨239, true, (378111/1000000)⟩, ⟨34, true, (172181/500000)⟩, ⟨28, true, (282433/1000000)⟩, ⟨24, true, (304697/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [15, 77, 76], ⟨189, true, (152397/500000)⟩⟩, ⟨.polynomial 66, [34, 41], ⟨234, true, (132947/1000000)⟩⟩, ⟨.polynomial 43, [4, 59], ⟨589, true, (33737/250000)⟩⟩, ⟨.polynomial 67, [37], ⟨13, true, (34819/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 30, 99, 105, 22, 51, 52], ⟨467, true, (191463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 91, 51, 104, 28, 93, 29], ⟨468, true, (13941/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 87, 47, 104, 29, 90, 30], ⟨478, true, (13941/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 85, 16, 105, 14, 39, 45], ⟨247, true, (391173/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (391173/1000000)⟩, ⟨478, true, (13941/125000)⟩, ⟨468, true, (13941/125000)⟩, ⟨467, true, (191463/1000000)⟩, ⟨13, true, (34819/100000)⟩, ⟨589, true, (33737/250000)⟩, ⟨234, true, (132947/1000000)⟩, ⟨189, true, (152397/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [78, 86, 17, 106, 109, 99, 35], ⟨267, true, (12679/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [79, 87, 18, 107, 15, 12, 46], ⟨278, true, (380827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [77, 24, 101, 104, 112, 6, 44], ⟨16, true, (158703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 97, 28, 105, 31, 96, 88], ⟨679, true, (25791/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 98, 29, 106, 49, 42, 11], ⟨689, true, (388201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [53, 8, 4, 105, 51, 33], ⟨269, true, (15113/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [78, 14, 0, 106, 36, 51], ⟨268, true, (9671/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 15, 1, 107, 108, 103, 45], ⟨368, true, (31807/250000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (31807/250000)⟩, ⟨268, true, (9671/100000)⟩, ⟨269, true, (15113/100000)⟩, ⟨689, true, (388201/1000000)⟩, ⟨679, true, (25791/250000)⟩, ⟨16, true, (158703/1000000)⟩, ⟨278, true, (380827/1000000)⟩, ⟨267, true, (12679/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨368, true, (31807/250000)⟩, ⟨268, true, (9671/100000)⟩, ⟨269, true, (15113/100000)⟩, ⟨689, true, (388201/1000000)⟩, ⟨679, true, (25791/250000)⟩, ⟨16, true, (158703/1000000)⟩, ⟨278, true, (380827/1000000)⟩, ⟨267, true, (12679/125000)⟩, ⟨247, true, (391173/1000000)⟩, ⟨478, true, (13941/125000)⟩, ⟨468, true, (13941/125000)⟩, ⟨467, true, (191463/1000000)⟩, ⟨13, true, (34819/100000)⟩, ⟨589, true, (33737/250000)⟩, ⟨234, true, (132947/1000000)⟩, ⟨189, true, (152397/500000)⟩, ⟨149, true, (141131/500000)⟩, ⟨239, true, (378111/1000000)⟩, ⟨34, true, (172181/500000)⟩, ⟨24, true, (304697/1000000)⟩, ⟨257, true, (131581/1000000)⟩, ⟨369, true, (135041/1000000)⟩, ⟨346, true, (26533/200000)⟩, ⟨356, true, (83293/500000)⟩, ⟨479, true, (48131/500000)⟩, ⟨279, true, (161791/1000000)⟩, ⟨129, true, (60321/500000)⟩, ⟨248, true, (30669/250000)⟩, ⟨18, true, (20397/62500)⟩, ⟨389, true, (414959/1000000)⟩, ⟨245, true, (416931/1000000)⟩, ⟨289, true, (355157/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 23, 27, 28, 29, 30, 35, 36, 37, 38, 45, 46, 48, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [41, 24, 25, 8, 70, 65, 29], ⟨378, true, (59243/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [40, 4, 3, 2, 31, 62, 61], ⟨456, true, (236753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [41, 55, 27, 8, 32, 63, 62], ⟨457, true, (63719/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [37, 56, 65, 2, 15, 31, 76], ⟨17, true, (165867/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [38, 57, 66, 3, 18, 31, 45], ⟨247, false, (57569/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [39, 58, 67, 4, 22, 36], ⟨279, true, (81171/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 64, 65, 3, 24, 83, 18], ⟨37, true, (47117/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 65, 66, 4, 29, 30, 70], ⟨367, true, (22389/200000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (22389/200000)⟩, ⟨37, true, (47117/125000)⟩, ⟨279, true, (81171/500000)⟩, ⟨247, false, (57569/100000)⟩, ⟨17, true, (165867/1000000)⟩, ⟨457, true, (63719/500000)⟩, ⟨456, true, (236753/1000000)⟩, ⟨378, true, (59243/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [15, 12], ⟨249, true, (355723/500000)⟩⟩, ⟨.polynomial 45, [16, 13], ⟨289, true, (355723/500000)⟩⟩, ⟨.polynomial 46, [88, 82, 11], ⟨28, true, (28271/100000)⟩⟩, ⟨.polynomial 0, [87, 83, 11], ⟨38, true, (78307/250000)⟩⟩, ⟨.polynomial 48, [87, 8, 70], ⟨15, true, (351867/1000000)⟩⟩, ⟨.polynomial 49, [84, 20, 5], ⟨237, true, (306377/1000000)⟩⟩, ⟨.polynomial 50, [85, 16, 35], ⟨239, true, (379171/1000000)⟩⟩, ⟨.polynomial 1, [84, 83, 13], ⟨245, true, (422753/1000000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (422753/1000000)⟩, ⟨239, true, (379171/1000000)⟩, ⟨237, true, (306377/1000000)⟩, ⟨15, true, (351867/1000000)⟩, ⟨38, true, (78307/250000)⟩, ⟨28, true, (28271/100000)⟩, ⟨289, true, (355723/500000)⟩, ⟨249, true, (355723/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [36, 10, 71], ⟨259, true, (386923/1000000)⟩⟩, ⟨.polynomial 51, [16, 79, 70], ⟨389, true, (105743/250000)⟩⟩, ⟨.polynomial 52, [15, 77, 76], ⟨145, true, (156719/500000)⟩⟩, ⟨.polynomial 72, [30, 43, 23], ⟨469, true, (390889/1000000)⟩⟩, ⟨.polynomial 3, [32, 94, 8, 7, 71], ⟨18, true, (33239/100000)⟩⟩, ⟨.polynomial 6, [100, 11, 10, 47, 61], ⟨29, true, (30933/250000)⟩⟩, ⟨.polynomial 54, [91, 16, 13, 29, 17], ⟨269, true, (18947/125000)⟩⟩, ⟨.polynomial 55, [92, 13, 50, 0, 64], ⟨268, true, (96893/1000000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (96893/1000000)⟩, ⟨269, true, (18947/125000)⟩, ⟨29, true, (30933/250000)⟩, ⟨18, true, (33239/100000)⟩, ⟨469, true, (390889/1000000)⟩, ⟨145, true, (156719/500000)⟩, ⟨389, true, (105743/250000)⟩, ⟨259, true, (386923/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [51, 84, 15, 85, 66], ⟨489, true, (4497/40000)⟩⟩, ⟨.polynomial 12, [91, 86, 90, 6, 63], ⟨148, true, (75561/500000)⟩⟩, ⟨.polynomial 15, [14, 87, 100, 91, 62], ⟨48, true, (6431/40000)⟩⟩, ⟨.polynomial 16, [97, 2, 17, 92, 61], ⟨248, true, (122883/1000000)⟩⟩, ⟨.polynomial 17, [6, 44, 101, 19, 77], ⟨129, true, (30297/250000)⟩⟩, ⟨.polynomial 18, [14, 82, 19, 91, 63], ⟨279, true, (162669/1000000)⟩⟩, ⟨.polynomial 56, [21, 83, 0, 5, 69], ⟨479, true, (96543/1000000)⟩⟩, ⟨.polynomial 57, [98, 27, 12, 24, 97, 106, 68], ⟨47, true, (21791/100000)⟩⟩]
def state27 : List Endpoint := [⟨47, true, (21791/100000)⟩, ⟨479, true, (96543/1000000)⟩, ⟨279, true, (162669/1000000)⟩, ⟨129, true, (30297/250000)⟩, ⟨248, true, (122883/1000000)⟩, ⟨48, true, (6431/40000)⟩, ⟨148, true, (75561/500000)⟩, ⟨489, true, (4497/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [96, 110, 19, 103, 44, 100, 83], ⟨126, true, (1083/8000)⟩⟩, ⟨.polynomial 25, [43, 11, 105, 24, 6, 10, 72], ⟨46, true, (11927/100000)⟩⟩, ⟨.polynomial 26, [93, 24, 43, 5, 8, 4, 75], ⟨178, true, (119189/1000000)⟩⟩, ⟨.polynomial 59, [22, 35, 92, 111, 109, 98, 81], ⟨356, true, (41983/250000)⟩⟩, ⟨.polynomial 27, [51, 107, 26, 99, 7, 36, 76], ⟨369, true, (2713/20000)⟩⟩, ⟨.polynomial 73, [107, 17, 19, 106, 22, 47, 76], ⟨346, true, (134867/1000000)⟩⟩, ⟨.polynomial 62, [57, 93, 29, 113, 16, 35, 87], ⟨257, true, (66097/500000)⟩⟩, ⟨.polynomial 69, [23, 42, 99, 15, 22, 49, 80], ⟨568, true, (6181/25000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (6181/25000)⟩, ⟨257, true, (66097/500000)⟩, ⟨346, true, (134867/1000000)⟩, ⟨369, true, (2713/20000)⟩, ⟨356, true, (41983/250000)⟩, ⟨178, true, (119189/1000000)⟩, ⟨46, true, (11927/100000)⟩, ⟨126, true, (1083/8000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨568, true, (6181/25000)⟩, ⟨257, true, (66097/500000)⟩, ⟨346, true, (134867/1000000)⟩, ⟨369, true, (2713/20000)⟩, ⟨356, true, (41983/250000)⟩, ⟨178, true, (119189/1000000)⟩, ⟨46, true, (11927/100000)⟩, ⟨126, true, (1083/8000)⟩, ⟨47, true, (21791/100000)⟩, ⟨479, true, (96543/1000000)⟩, ⟨279, true, (162669/1000000)⟩, ⟨129, true, (30297/250000)⟩, ⟨248, true, (122883/1000000)⟩, ⟨48, true, (6431/40000)⟩, ⟨148, true, (75561/500000)⟩, ⟨268, true, (96893/1000000)⟩, ⟨269, true, (18947/125000)⟩, ⟨18, true, (33239/100000)⟩, ⟨389, true, (105743/250000)⟩, ⟨245, true, (422753/1000000)⟩, ⟨237, true, (306377/1000000)⟩, ⟨15, true, (351867/1000000)⟩, ⟨38, true, (78307/250000)⟩, ⟨289, true, (355723/500000)⟩, ⟨249, true, (355723/500000)⟩, ⟨37, true, (47117/125000)⟩, ⟨247, false, (57569/100000)⟩, ⟨17, true, (165867/1000000)⟩, ⟨679, true, (25791/250000)⟩, ⟨16, true, (158703/1000000)⟩, ⟨247, true, (391173/1000000)⟩, ⟨478, true, (13941/125000)⟩, ⟨467, true, (191463/1000000)⟩, ⟨13, true, (34819/100000)⟩, ⟨589, true, (33737/250000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 22, 24, 26, 27, 28, 30, 31, 33, 35, 36, 44, 45, 48, 49, 51, 52, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [33, 56, 17, 65, 22, 57, 38], ⟨79, true, (37771/250000)⟩⟩, ⟨.polynomial 70, [81, 57, 79, 19, 26, 35, 49], ⟨357, true, (81023/500000)⟩⟩, ⟨.polynomial 30, [83, 8, 74], ⟨24, true, (30527/100000)⟩⟩, ⟨.polynomial 63, [84, 78, 18], ⟨28, true, (282893/1000000)⟩⟩, ⟨.polynomial 31, [83, 10, 6], ⟨34, true, (347137/1000000)⟩⟩, ⟨.polynomial 35, [79, 21, 8], ⟨239, true, (190113/500000)⟩⟩, ⟨.polynomial 37, [77, 21, 6], ⟨258, true, (437133/1000000)⟩⟩, ⟨.polynomial 39, [5, 72, 65], ⟨359, true, (174023/500000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (174023/500000)⟩, ⟨258, true, (437133/1000000)⟩, ⟨239, true, (190113/500000)⟩, ⟨34, true, (347137/1000000)⟩, ⟨28, true, (282893/1000000)⟩, ⟨24, true, (30527/100000)⟩, ⟨357, true, (81023/500000)⟩, ⟨79, true, (37771/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [70, 17, 65], ⟨149, true, (282543/1000000)⟩⟩, ⟨.polynomial 71, [41, 18, 37], ⟨469, true, (39117/100000)⟩⟩, ⟨.polynomial 41, [15, 67, 66], ⟨189, true, (305189/1000000)⟩⟩, ⟨.polynomial 66, [31, 37], ⟨234, true, (33491/250000)⟩⟩, ⟨.polynomial 43, [4, 49], ⟨589, true, (135911/1000000)⟩⟩, ⟨.polynomial 67, [34], ⟨13, true, (351867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 29, 89, 95, 22, 44, 45], ⟨467, true, (96751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 81, 44, 94, 28, 83, 29], ⟨468, true, (111601/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (111601/1000000)⟩, ⟨467, true, (96751/500000)⟩, ⟨13, true, (351867/1000000)⟩, ⟨589, true, (135911/1000000)⟩, ⟨234, true, (33491/250000)⟩, ⟨189, true, (305189/1000000)⟩, ⟨469, true, (39117/100000)⟩, ⟨149, true, (282543/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 77, 43, 94, 29, 80, 30], ⟨478, true, (111601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 75, 16, 95, 14, 36, 41], ⟨247, true, (196741/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 76, 17, 96, 99, 89, 34], ⟨267, true, (50827/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [69, 77, 18, 97, 15, 12, 42], ⟨278, true, (191617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 24, 91, 94, 102, 6, 41], ⟨16, true, (159649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 87, 28, 95, 31, 86, 78], ⟨679, true, (103293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 88, 29, 96, 45, 40, 11], ⟨689, true, (390547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 8, 4, 95, 47, 33], ⟨269, true, (151903/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (151903/1000000)⟩, ⟨689, true, (390547/1000000)⟩, ⟨679, true, (103293/1000000)⟩, ⟨16, true, (159649/1000000)⟩, ⟨278, true, (191617/500000)⟩, ⟨267, true, (50827/500000)⟩, ⟨247, true, (196741/500000)⟩, ⟨478, true, (111601/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 14, 0, 96, 36, 47], ⟨268, true, (3879/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 15, 1, 97, 98, 93, 43], ⟨368, true, (1601/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 35, 36, 8, 99, 94, 44], ⟨378, true, (120713/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 4, 3, 2, 46, 91, 90], ⟨456, true, (240221/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 84, 38, 8, 47, 92, 91], ⟨457, true, (128057/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [66, 85, 94, 2, 15, 46, 105], ⟨17, true, (41829/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [67, 86, 95, 3, 18, 42, 74], ⟨247, false, (143877/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 87, 96, 4, 25, 54], ⟨279, true, (81413/500000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (81413/500000)⟩, ⟨247, false, (143877/250000)⟩, ⟨17, true, (41829/250000)⟩, ⟨457, true, (128057/1000000)⟩, ⟨456, true, (240221/1000000)⟩, ⟨378, true, (120713/500000)⟩, ⟨368, true, (1601/12500)⟩, ⟨268, true, (3879/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (81413/500000)⟩, ⟨247, false, (143877/250000)⟩, ⟨17, true, (41829/250000)⟩, ⟨457, true, (128057/1000000)⟩, ⟨456, true, (240221/1000000)⟩, ⟨378, true, (120713/500000)⟩, ⟨368, true, (1601/12500)⟩, ⟨268, true, (3879/40000)⟩, ⟨269, true, (151903/1000000)⟩, ⟨689, true, (390547/1000000)⟩, ⟨679, true, (103293/1000000)⟩, ⟨16, true, (159649/1000000)⟩, ⟨267, true, (50827/500000)⟩, ⟨247, true, (196741/500000)⟩, ⟨478, true, (111601/1000000)⟩, ⟨468, true, (111601/1000000)⟩, ⟨467, true, (96751/500000)⟩, ⟨13, true, (351867/1000000)⟩, ⟨589, true, (135911/1000000)⟩, ⟨189, true, (305189/1000000)⟩, ⟨149, true, (282543/1000000)⟩, ⟨34, true, (347137/1000000)⟩, ⟨257, true, (66097/500000)⟩, ⟨346, true, (134867/1000000)⟩, ⟨369, true, (2713/20000)⟩, ⟨356, true, (41983/250000)⟩, ⟨479, true, (96543/1000000)⟩, ⟨129, true, (30297/250000)⟩, ⟨248, true, (122883/1000000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 33, 34, 35, 36, 41, 43, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 55, 56, 3, 21, 74, 17], ⟨37, true, (189729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 56, 57, 4, 24, 26, 61], ⟨367, true, (56269/500000)⟩⟩, ⟨.polynomial 44, [14, 12], ⟨249, true, (711797/1000000)⟩⟩, ⟨.polynomial 45, [15, 13], ⟨289, true, (711797/1000000)⟩⟩, ⟨.polynomial 46, [79, 73, 11], ⟨28, true, (11319/40000)⟩⟩, ⟨.polynomial 0, [78, 74, 11], ⟨38, true, (1963/6250)⟩⟩, ⟨.polynomial 48, [78, 8, 61], ⟨15, true, (88329/250000)⟩⟩, ⟨.polynomial 49, [75, 19, 5], ⟨237, true, (38399/125000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (38399/125000)⟩, ⟨15, true, (88329/250000)⟩, ⟨38, true, (1963/6250)⟩, ⟨28, true, (11319/40000)⟩, ⟨289, true, (711797/1000000)⟩, ⟨249, true, (711797/1000000)⟩, ⟨367, true, (56269/500000)⟩, ⟨37, true, (189729/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [76, 16, 32], ⟨239, true, (380553/1000000)⟩⟩, ⟨.polynomial 1, [75, 74, 13], ⟨245, true, (426221/1000000)⟩⟩, ⟨.polynomial 68, [32, 10, 62], ⟨259, true, (19401/50000)⟩⟩, ⟨.polynomial 51, [16, 70, 61], ⟨389, true, (213713/500000)⟩⟩, ⟨.polynomial 52, [15, 68, 67], ⟨145, true, (314057/1000000)⟩⟩, ⟨.polynomial 72, [29, 39, 23], ⟨469, true, (196669/500000)⟩⟩, ⟨.polynomial 3, [31, 85, 8, 7, 62], ⟨18, true, (335417/1000000)⟩⟩, ⟨.polynomial 6, [91, 11, 10, 42, 52], ⟨29, true, (124003/1000000)⟩⟩]
def state34 : List Endpoint := [⟨29, true, (124003/1000000)⟩, ⟨18, true, (335417/1000000)⟩, ⟨469, true, (196669/500000)⟩, ⟨145, true, (314057/1000000)⟩, ⟨389, true, (213713/500000)⟩, ⟨259, true, (19401/50000)⟩, ⟨245, true, (426221/1000000)⟩, ⟨239, true, (380553/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [82, 16, 13, 28, 17], ⟨269, true, (152039/1000000)⟩⟩, ⟨.polynomial 55, [83, 13, 45, 0, 55], ⟨268, true, (97031/1000000)⟩⟩, ⟨.polynomial 11, [46, 75, 15, 76, 57], ⟨489, true, (9/80)⟩⟩, ⟨.polynomial 12, [82, 77, 81, 6, 54], ⟨148, true, (30249/200000)⟩⟩, ⟨.polynomial 15, [14, 78, 91, 82, 53], ⟨48, true, (32189/200000)⟩⟩, ⟨.polynomial 16, [88, 2, 17, 83, 52], ⟨248, true, (61473/500000)⟩⟩, ⟨.polynomial 17, [6, 42, 92, 19, 68], ⟨129, true, (121361/1000000)⟩⟩, ⟨.polynomial 18, [14, 73, 19, 82, 54], ⟨279, true, (162927/1000000)⟩⟩]
def state35 : List Endpoint := [⟨279, true, (162927/1000000)⟩, ⟨129, true, (121361/1000000)⟩, ⟨248, true, (61473/500000)⟩, ⟨48, true, (32189/200000)⟩, ⟨148, true, (30249/200000)⟩, ⟨489, true, (9/80)⟩, ⟨268, true, (97031/1000000)⟩, ⟨269, true, (152039/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [21, 74, 0, 5, 60], ⟨479, true, (96627/1000000)⟩⟩, ⟨.polynomial 57, [89, 27, 12, 24, 88, 97, 59], ⟨47, true, (10969/50000)⟩⟩, ⟨.polynomial 24, [87, 101, 19, 94, 43, 91, 74], ⟨126, true, (67969/500000)⟩⟩, ⟨.polynomial 25, [42, 11, 96, 24, 6, 10, 63], ⟨46, true, (119467/1000000)⟩⟩, ⟨.polynomial 26, [84, 24, 42, 5, 8, 4, 66], ⟨178, true, (59663/500000)⟩⟩, ⟨.polynomial 59, [22, 35, 83, 102, 100, 89, 72], ⟨356, true, (84293/500000)⟩⟩, ⟨.polynomial 27, [49, 98, 26, 90, 7, 36, 67], ⟨369, true, (13589/100000)⟩⟩, ⟨.polynomial 73, [98, 17, 19, 97, 22, 46, 67], ⟨346, true, (135809/1000000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (135809/1000000)⟩, ⟨369, true, (13589/100000)⟩, ⟨356, true, (84293/500000)⟩, ⟨178, true, (59663/500000)⟩, ⟨46, true, (119467/1000000)⟩, ⟨126, true, (67969/500000)⟩, ⟨47, true, (10969/50000)⟩, ⟨479, true, (96627/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [22, 41, 89, 14, 21, 47, 70], ⟨568, true, (250109/1000000)⟩⟩, ⟨.polynomial 29, [50, 83, 18, 92, 27, 84, 65], ⟨79, true, (19029/125000)⟩⟩, ⟨.polynomial 70, [108, 84, 106, 22, 33, 52, 76], ⟨357, true, (163343/1000000)⟩⟩, ⟨.polynomial 30, [110, 7, 101], ⟨24, true, (305467/1000000)⟩⟩, ⟨.polynomial 63, [111, 105, 18], ⟨28, true, (283031/1000000)⟩⟩, ⟨.polynomial 31, [110, 9, 5], ⟨34, true, (87069/250000)⟩⟩, ⟨.polynomial 35, [106, 21, 7], ⟨239, true, (380929/1000000)⟩⟩, ⟨.polynomial 37, [104, 21, 6], ⟨258, true, (22007/50000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (22007/50000)⟩, ⟨239, true, (380929/1000000)⟩, ⟨34, true, (87069/250000)⟩, ⟨28, true, (283031/1000000)⟩, ⟨24, true, (305467/1000000)⟩, ⟨357, true, (163343/1000000)⟩, ⟨79, true, (19029/125000)⟩, ⟨568, true, (250109/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨258, true, (22007/50000)⟩, ⟨239, true, (380929/1000000)⟩, ⟨34, true, (87069/250000)⟩, ⟨28, true, (283031/1000000)⟩, ⟨24, true, (305467/1000000)⟩, ⟨357, true, (163343/1000000)⟩, ⟨79, true, (19029/125000)⟩, ⟨346, true, (135809/1000000)⟩, ⟨369, true, (13589/100000)⟩, ⟨356, true, (84293/500000)⟩, ⟨178, true, (59663/500000)⟩, ⟨126, true, (67969/500000)⟩, ⟨47, true, (10969/50000)⟩, ⟨479, true, (96627/1000000)⟩, ⟨279, true, (162927/1000000)⟩, ⟨129, true, (121361/1000000)⟩, ⟨248, true, (61473/500000)⟩, ⟨48, true, (32189/200000)⟩, ⟨148, true, (30249/200000)⟩, ⟨268, true, (97031/1000000)⟩, ⟨269, true, (152039/1000000)⟩, ⟨18, true, (335417/1000000)⟩, ⟨389, true, (213713/500000)⟩, ⟨245, true, (426221/1000000)⟩, ⟨237, true, (38399/125000)⟩, ⟨15, true, (88329/250000)⟩, ⟨289, true, (711797/1000000)⟩, ⟨249, true, (711797/1000000)⟩, ⟨247, false, (143877/250000)⟩, ⟨17, true, (41829/250000)⟩, ⟨378, true, (120713/500000)⟩, ⟨679, true, (103293/1000000)⟩, ⟨16, true, (159649/1000000)⟩, ⟨247, true, (196741/500000)⟩, ⟨478, true, (111601/1000000)⟩, ⟨467, true, (96751/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 28, 30, 32, 33, 36, 37, 41, 42, 45, 50, 51, 53, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [5, 66, 59], ⟨359, true, (349343/1000000)⟩⟩, ⟨.polynomial 65, [64, 14, 59], ⟨149, true, (282627/1000000)⟩⟩, ⟨.polynomial 71, [37, 15, 33], ⟨469, true, (196711/500000)⟩⟩, ⟨.polynomial 41, [13, 61, 60], ⟨189, true, (152663/500000)⟩⟩, ⟨.polynomial 66, [28, 32], ⟨234, true, (43/320)⟩⟩, ⟨.polynomial 43, [4, 43], ⟨589, true, (68209/500000)⟩⟩, ⟨.polynomial 74, [36, 42], ⟨678, true, (37431/200000)⟩⟩, ⟨.polynomial 67, [32], ⟨13, true, (88329/250000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (88329/250000)⟩, ⟨678, true, (37431/200000)⟩, ⟨589, true, (68209/500000)⟩, ⟨234, true, (43/320)⟩, ⟨189, true, (152663/500000)⟩, ⟨469, true, (196711/500000)⟩, ⟨149, true, (282627/1000000)⟩, ⟨359, true, (349343/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 27, 84, 90, 20, 41, 42], ⟨467, true, (12149/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 76, 41, 89, 26, 78, 27], ⟨468, true, (27911/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 72, 39, 89, 27, 75, 28], ⟨478, true, (27911/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [62, 70, 17, 90, 15, 34, 38], ⟨247, true, (98677/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [63, 71, 18, 91, 94, 84, 32], ⟨267, true, (101723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [64, 72, 19, 92, 16, 13, 39], ⟨278, true, (384379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [62, 23, 86, 89, 97, 6, 39], ⟨16, true, (80011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 82, 26, 90, 29, 81, 73], ⟨679, true, (25833/250000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (25833/250000)⟩, ⟨16, true, (80011/500000)⟩, ⟨278, true, (384379/1000000)⟩, ⟨267, true, (101723/1000000)⟩, ⟨247, true, (98677/250000)⟩, ⟨478, true, (27911/250000)⟩, ⟨468, true, (27911/250000)⟩, ⟨467, true, (12149/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 83, 27, 91, 42, 38, 12], ⟨689, true, (195877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [45, 8, 4, 90, 44, 31], ⟨269, true, (7607/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 15, 0, 91, 34, 44], ⟨268, true, (97057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 16, 1, 92, 93, 88, 41], ⟨368, true, (64277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 33, 34, 8, 94, 89, 42], ⟨378, true, (121949/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 4, 3, 2, 44, 86, 85], ⟨456, true, (242229/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [65, 79, 36, 8, 45, 87, 86], ⟨457, true, (64213/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 80, 89, 2, 15, 44, 100], ⟨17, true, (10499/62500)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (10499/62500)⟩, ⟨457, true, (64213/500000)⟩, ⟨456, true, (242229/1000000)⟩, ⟨378, true, (121949/500000)⟩, ⟨368, true, (64277/500000)⟩, ⟨268, true, (97057/1000000)⟩, ⟨269, true, (7607/50000)⟩, ⟨689, true, (195877/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [62, 81, 90, 3, 19, 40, 69], ⟨247, false, (575437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 82, 91, 4, 26, 51], ⟨279, true, (162983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 88, 89, 3, 28, 107, 18], ⟨37, true, (190241/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [64, 89, 90, 4, 34, 36, 94], ⟨367, true, (22561/200000)⟩⟩, ⟨.polynomial 44, [15, 12], ⟨249, true, (142381/200000)⟩⟩, ⟨.polynomial 45, [16, 13], ⟨289, true, (142381/200000)⟩⟩, ⟨.polynomial 46, [112, 106, 11], ⟨28, true, (283057/1000000)⟩⟩, ⟨.polynomial 0, [111, 107, 11], ⟨38, true, (157277/500000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (157277/500000)⟩, ⟨28, true, (283057/1000000)⟩, ⟨289, true, (142381/200000)⟩, ⟨249, true, (142381/200000)⟩, ⟨367, true, (22561/200000)⟩, ⟨37, true, (190241/500000)⟩, ⟨279, true, (162983/1000000)⟩, ⟨247, false, (575437/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨38, true, (157277/500000)⟩, ⟨28, true, (283057/1000000)⟩, ⟨289, true, (142381/200000)⟩, ⟨249, true, (142381/200000)⟩, ⟨367, true, (22561/200000)⟩, ⟨37, true, (190241/500000)⟩, ⟨279, true, (162983/1000000)⟩, ⟨247, false, (575437/1000000)⟩, ⟨17, true, (10499/62500)⟩, ⟨457, true, (64213/500000)⟩, ⟨456, true, (242229/1000000)⟩, ⟨378, true, (121949/500000)⟩, ⟨368, true, (64277/500000)⟩, ⟨269, true, (7607/50000)⟩, ⟨679, true, (25833/250000)⟩, ⟨16, true, (80011/500000)⟩, ⟨267, true, (101723/1000000)⟩, ⟨247, true, (98677/250000)⟩, ⟨478, true, (27911/250000)⟩, ⟨468, true, (27911/250000)⟩, ⟨467, true, (12149/62500)⟩, ⟨13, true, (88329/250000)⟩, ⟨678, true, (37431/200000)⟩, ⟨589, true, (68209/500000)⟩, ⟨189, true, (152663/500000)⟩, ⟨149, true, (282627/1000000)⟩, ⟨369, true, (13589/100000)⟩, ⟨479, true, (96627/1000000)⟩, ⟨129, true, (121361/1000000)⟩, ⟨248, true, (61473/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 40, 45, 47, 48, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [73, 8, 56], ⟨15, true, (5531/15625)⟩⟩, ⟨.polynomial 49, [70, 17, 5], ⟨237, true, (38441/125000)⟩⟩, ⟨.polynomial 50, [71, 15, 28], ⟨239, true, (38103/100000)⟩⟩, ⟨.polynomial 1, [70, 69, 13], ⟨245, true, (428229/1000000)⟩⟩, ⟨.polynomial 51, [15, 64, 55], ⟨389, true, (214949/500000)⟩⟩, ⟨.polynomial 52, [14, 62, 61], ⟨145, true, (157213/500000)⟩⟩, ⟨.polynomial 72, [26, 33, 20], ⟨469, true, (394343/1000000)⟩⟩, ⟨.polynomial 3, [28, 79, 7, 6, 56], ⟨18, true, (67341/200000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (67341/200000)⟩, ⟨469, true, (394343/1000000)⟩, ⟨145, true, (157213/500000)⟩, ⟨389, true, (214949/500000)⟩, ⟨245, true, (428229/1000000)⟩, ⟨239, true, (38103/100000)⟩, ⟨237, true, (38441/125000)⟩, ⟨15, true, (5531/15625)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [85, 10, 9, 36, 46], ⟨29, true, (15511/125000)⟩⟩, ⟨.polynomial 54, [76, 15, 12, 25, 16], ⟨269, true, (152187/1000000)⟩⟩, ⟨.polynomial 55, [77, 12, 39, 0, 49], ⟨268, true, (3883/40000)⟩⟩, ⟨.polynomial 11, [40, 69, 14, 70, 51], ⟨489, true, (112523/1000000)⟩⟩, ⟨.polynomial 12, [76, 71, 75, 6, 48], ⟨148, true, (151319/1000000)⟩⟩, ⟨.polynomial 15, [13, 72, 85, 76, 47], ⟨48, true, (161039/1000000)⟩⟩, ⟨.polynomial 16, [82, 2, 16, 77, 46], ⟨248, true, (61483/500000)⟩⟩, ⟨.polynomial 75, [78, 38, 10, 74, 49], ⟨489, true, (112981/1000000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (112981/1000000)⟩, ⟨248, true, (61483/500000)⟩, ⟨48, true, (161039/1000000)⟩, ⟨148, true, (151319/1000000)⟩, ⟨489, true, (112523/1000000)⟩, ⟨268, true, (3883/40000)⟩, ⟨269, true, (152187/1000000)⟩, ⟨29, true, (15511/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 17, [7, 41, 87, 19, 63], ⟨129, true, (60707/500000)⟩⟩, ⟨.polynomial 18, [14, 68, 19, 77, 49], ⟨279, true, (81507/500000)⟩⟩, ⟨.polynomial 56, [21, 69, 0, 2, 55], ⟨479, true, (96739/1000000)⟩⟩, ⟨.polynomial 57, [84, 27, 13, 24, 83, 92, 54], ⟨47, true, (44009/200000)⟩⟩, ⟨.polynomial 24, [82, 96, 19, 89, 41, 86, 69], ⟨126, true, (13617/100000)⟩⟩, ⟨.polynomial 25, [40, 12, 91, 24, 7, 11, 58], ⟨46, true, (119539/1000000)⟩⟩, ⟨.polynomial 26, [79, 24, 40, 5, 9, 4, 61], ⟨178, true, (119379/1000000)⟩⟩, ⟨.polynomial 59, [22, 35, 78, 97, 95, 84, 67], ⟨356, true, (168927/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (168927/1000000)⟩, ⟨178, true, (119379/1000000)⟩, ⟨46, true, (119539/1000000)⟩, ⟨126, true, (13617/100000)⟩, ⟨47, true, (44009/200000)⟩, ⟨479, true, (96739/1000000)⟩, ⟨279, true, (81507/500000)⟩, ⟨129, true, (60707/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [48, 93, 26, 85, 7, 36, 62], ⟨369, true, (67999/500000)⟩⟩, ⟨.polynomial 73, [93, 18, 20, 92, 22, 44, 62], ⟨346, true, (68129/500000)⟩⟩, ⟨.polynomial 29, [47, 77, 18, 86, 26, 78, 59], ⟨79, true, (1909/12500)⟩⟩, ⟨.polynomial 70, [102, 78, 100, 22, 32, 50, 70], ⟨357, true, (32799/200000)⟩⟩, ⟨.polynomial 30, [104, 6, 95], ⟨24, true, (305539/1000000)⟩⟩, ⟨.polynomial 31, [103, 7, 3], ⟨34, true, (348797/1000000)⟩⟩, ⟨.polynomial 35, [99, 20, 5], ⟨239, true, (76237/200000)⟩⟩, ⟨.polynomial 76, [47, 20, 53], ⟨278, true, (385953/1000000)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (385953/1000000)⟩, ⟨239, true, (76237/200000)⟩, ⟨34, true, (348797/1000000)⟩, ⟨24, true, (305539/1000000)⟩, ⟨357, true, (32799/200000)⟩, ⟨79, true, (1909/12500)⟩, ⟨346, true, (68129/500000)⟩, ⟨369, true, (67999/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 39, [4, 92, 85], ⟨359, true, (69999/200000)⟩⟩, ⟨.polynomial 65, [90, 14, 85], ⟨149, true, (282739/1000000)⟩⟩, ⟨.polynomial 71, [54, 15, 48], ⟨469, true, (78891/200000)⟩⟩, ⟨.polynomial 41, [12, 87, 86], ⟨189, true, (305379/1000000)⟩⟩, ⟨.polynomial 66, [34, 43], ⟨234, true, (134543/1000000)⟩⟩, ⟨.polynomial 43, [4, 69], ⟨589, true, (4271/31250)⟩⟩, ⟨.polynomial 74, [49, 68], ⟨678, true, (189071/1000000)⟩⟩, ⟨.polynomial 67, [38], ⟨13, true, (5531/15625)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (5531/15625)⟩, ⟨678, true, (189071/1000000)⟩, ⟨589, true, (4271/31250)⟩, ⟨234, true, (134543/1000000)⟩, ⟨189, true, (305379/1000000)⟩, ⟨469, true, (78891/200000)⟩, ⟨149, true, (282739/1000000)⟩, ⟨359, true, (69999/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨13, true, (5531/15625)⟩, ⟨678, true, (189071/1000000)⟩, ⟨589, true, (4271/31250)⟩, ⟨234, true, (134543/1000000)⟩, ⟨189, true, (305379/1000000)⟩, ⟨469, true, (78891/200000)⟩, ⟨149, true, (282739/1000000)⟩, ⟨278, true, (385953/1000000)⟩, ⟨239, true, (76237/200000)⟩, ⟨34, true, (348797/1000000)⟩, ⟨24, true, (305539/1000000)⟩, ⟨79, true, (1909/12500)⟩, ⟨346, true, (68129/500000)⟩, ⟨369, true, (67999/500000)⟩, ⟨356, true, (168927/1000000)⟩, ⟨126, true, (13617/100000)⟩, ⟨47, true, (44009/200000)⟩, ⟨479, true, (96739/1000000)⟩, ⟨279, true, (81507/500000)⟩, ⟨129, true, (60707/500000)⟩, ⟨489, true, (112981/1000000)⟩, ⟨248, true, (61483/500000)⟩, ⟨48, true, (161039/1000000)⟩, ⟨148, true, (151319/1000000)⟩, ⟨268, true, (3883/40000)⟩, ⟨269, true, (152187/1000000)⟩, ⟨18, true, (67341/200000)⟩, ⟨389, true, (214949/500000)⟩, ⟨245, true, (428229/1000000)⟩, ⟨15, true, (5531/15625)⟩, ⟨289, true, (142381/200000)⟩, ⟨249, true, (142381/200000)⟩, ⟨247, false, (575437/1000000)⟩, ⟨17, true, (10499/62500)⟩, ⟨16, true, (80011/500000)⟩, ⟨247, true, (98677/250000)⟩, ⟨478, true, (27911/250000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 35, 36, 39, 42, 43, 47, 48, 55, 57, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 24, 76, 82, 16, 35, 36], ⟨467, true, (97411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [55, 68, 35, 81, 23, 70, 24], ⟨468, true, (111669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [54, 64, 35, 81, 24, 67, 25], ⟨478, true, (111669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 62, 14, 82, 13, 31, 34], ⟨247, true, (98837/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [55, 63, 15, 83, 86, 76, 29], ⟨267, true, (6359/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [53, 19, 77, 80, 88, 5, 34], ⟨16, true, (80097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 73, 21, 81, 24, 72, 64], ⟨679, true, (6459/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 74, 22, 82, 37, 34, 11], ⟨689, true, (392383/1000000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (392383/1000000)⟩, ⟨679, true, (6459/62500)⟩, ⟨16, true, (80097/500000)⟩, ⟨267, true, (6359/62500)⟩, ⟨247, true, (98837/250000)⟩, ⟨478, true, (111669/1000000)⟩, ⟨468, true, (111669/1000000)⟩, ⟨467, true, (97411/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [40, 7, 3, 81, 39, 26], ⟨269, true, (76109/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [55, 14, 0, 82, 30, 39], ⟨268, true, (48541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 15, 1, 83, 84, 79, 37], ⟨368, true, (128817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 28, 29, 7, 85, 80, 38], ⟨378, true, (12263/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 4, 3, 2, 40, 77, 76], ⟨456, true, (243369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 70, 31, 20, 41, 78, 77], ⟨457, true, (128639/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [53, 71, 80, 2, 14, 40, 91], ⟨17, true, (42069/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [54, 72, 81, 3, 18, 36, 61], ⟨247, false, (575409/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, false, (575409/1000000)⟩, ⟨17, true, (42069/250000)⟩, ⟨457, true, (128639/1000000)⟩, ⟨456, true, (243369/1000000)⟩, ⟨378, true, (12263/50000)⟩, ⟨368, true, (128817/1000000)⟩, ⟨268, true, (48541/500000)⟩, ⟨269, true, (76109/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 73, 82, 4, 24, 46], ⟨279, true, (81519/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 79, 80, 3, 26, 98, 17], ⟨37, true, (380951/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 80, 81, 4, 30, 32, 85], ⟨367, true, (112937/1000000)⟩⟩, ⟨.polynomial 44, [14, 12], ⟨249, true, (355969/500000)⟩⟩, ⟨.polynomial 45, [15, 13], ⟨289, true, (355969/500000)⟩⟩, ⟨.polynomial 46, [103, 97, 11], ⟨28, true, (141541/500000)⟩⟩, ⟨.polynomial 0, [102, 98, 11], ⟨38, true, (314817/1000000)⟩⟩, ⟨.polynomial 48, [102, 8, 85], ⟨15, true, (88569/250000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (88569/250000)⟩, ⟨38, true, (314817/1000000)⟩, ⟨28, true, (141541/500000)⟩, ⟨289, true, (355969/500000)⟩, ⟨249, true, (355969/500000)⟩, ⟨367, true, (112937/1000000)⟩, ⟨37, true, (380951/1000000)⟩, ⟨279, true, (81519/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [99, 19, 5], ⟨237, true, (307681/1000000)⟩⟩, ⟨.polynomial 50, [100, 16, 38], ⟨239, true, (11913/31250)⟩⟩, ⟨.polynomial 1, [99, 98, 13], ⟨245, true, (429369/1000000)⟩⟩, ⟨.polynomial 51, [15, 93, 84], ⟨389, true, (21563/50000)⟩⟩, ⟨.polynomial 52, [14, 91, 90], ⟨145, true, (314639/1000000)⟩⟩, ⟨.polynomial 72, [28, 46, 22], ⟨469, true, (78981/200000)⟩⟩, ⟨.polynomial 3, [30, 108, 7, 6, 85], ⟨18, true, (337311/1000000)⟩⟩, ⟨.polynomial 6, [114, 10, 9, 50, 76], ⟨29, true, (62057/500000)⟩⟩]
def state50 : List Endpoint := [⟨29, true, (62057/500000)⟩, ⟨18, true, (337311/1000000)⟩, ⟨469, true, (78981/200000)⟩, ⟨145, true, (314639/1000000)⟩, ⟨389, true, (21563/50000)⟩, ⟨245, true, (429369/1000000)⟩, ⟨239, true, (11913/31250)⟩, ⟨237, true, (307681/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨29, true, (62057/500000)⟩, ⟨18, true, (337311/1000000)⟩, ⟨469, true, (78981/200000)⟩, ⟨145, true, (314639/1000000)⟩, ⟨389, true, (21563/50000)⟩, ⟨245, true, (429369/1000000)⟩, ⟨239, true, (11913/31250)⟩, ⟨237, true, (307681/1000000)⟩, ⟨15, true, (88569/250000)⟩, ⟨38, true, (314817/1000000)⟩, ⟨289, true, (355969/500000)⟩, ⟨249, true, (355969/500000)⟩, ⟨37, true, (380951/1000000)⟩, ⟨279, true, (81519/500000)⟩, ⟨247, false, (575409/1000000)⟩, ⟨17, true, (42069/250000)⟩, ⟨378, true, (12263/50000)⟩, ⟨368, true, (128817/1000000)⟩, ⟨679, true, (6459/62500)⟩, ⟨16, true, (80097/500000)⟩, ⟨267, true, (6359/62500)⟩, ⟨247, true, (98837/250000)⟩, ⟨478, true, (111669/1000000)⟩, ⟨468, true, (111669/1000000)⟩, ⟨467, true, (97411/500000)⟩, ⟨13, true, (5531/15625)⟩, ⟨678, true, (189071/1000000)⟩, ⟨589, true, (4271/31250)⟩, ⟨189, true, (305379/1000000)⟩, ⟨149, true, (282739/1000000)⟩, ⟨489, true, (112981/1000000)⟩, ⟨248, true, (61483/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 52, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 54, [68, 13, 11, 20, 14], ⟨269, true, (30447/200000)⟩⟩, ⟨.polynomial 55, [69, 11, 32, 0, 42], ⟨268, true, (1517/15625)⟩⟩, ⟨.polynomial 12, [67, 62, 66, 5, 40], ⟨148, true, (151361/1000000)⟩⟩, ⟨.polynomial 15, [12, 63, 76, 67, 39], ⟨48, true, (40273/250000)⟩⟩, ⟨.polynomial 16, [73, 34, 14, 68, 38], ⟨248, true, (123039/1000000)⟩⟩, ⟨.polynomial 75, [69, 32, 9, 65, 41], ⟨489, true, (113303/1000000)⟩⟩, ⟨.polynomial 17, [6, 35, 78, 17, 54], ⟨129, true, (121443/1000000)⟩⟩, ⟨.polynomial 18, [13, 59, 17, 68, 41], ⟨279, true, (163047/1000000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (163047/1000000)⟩, ⟨129, true, (121443/1000000)⟩, ⟨489, true, (113303/1000000)⟩, ⟨248, true, (123039/1000000)⟩, ⟨48, true, (40273/250000)⟩, ⟨148, true, (151361/1000000)⟩, ⟨268, true, (1517/15625)⟩, ⟨269, true, (30447/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [19, 60, 0, 2, 47], ⟨479, true, (96807/1000000)⟩⟩, ⟨.polynomial 57, [75, 24, 12, 21, 74, 83, 46], ⟨47, true, (220367/1000000)⟩⟩, ⟨.polynomial 24, [73, 87, 18, 80, 35, 77, 60], ⟨126, true, (5451/40000)⟩⟩, ⟨.polynomial 25, [34, 11, 82, 22, 7, 10, 50], ⟨46, true, (119567/1000000)⟩⟩, ⟨.polynomial 26, [70, 22, 34, 5, 9, 4, 53], ⟨178, true, (29851/250000)⟩⟩, ⟨.polynomial 59, [21, 30, 69, 88, 86, 75, 58], ⟨356, true, (169103/1000000)⟩⟩, ⟨.polynomial 27, [42, 84, 24, 76, 7, 31, 54], ⟨369, true, (34013/250000)⟩⟩, ⟨.polynomial 73, [84, 17, 19, 83, 21, 38, 54], ⟨346, true, (136497/1000000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (136497/1000000)⟩, ⟨369, true, (34013/250000)⟩, ⟨356, true, (169103/1000000)⟩, ⟨178, true, (29851/250000)⟩, ⟨46, true, (119567/1000000)⟩, ⟨126, true, (5451/40000)⟩, ⟨47, true, (220367/1000000)⟩, ⟨479, true, (96807/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [41, 68, 17, 77, 25, 69, 51], ⟨79, true, (76477/500000)⟩⟩, ⟨.polynomial 70, [93, 69, 91, 21, 29, 44, 61], ⟨357, true, (20541/125000)⟩⟩, ⟨.polynomial 30, [95, 6, 86], ⟨24, true, (305567/1000000)⟩⟩, ⟨.polynomial 31, [94, 7, 3], ⟨34, true, (43633/125000)⟩⟩, ⟨.polynomial 35, [90, 19, 5], ⟨239, true, (381287/1000000)⟩⟩, ⟨.polynomial 76, [41, 19, 47], ⟨278, true, (387903/1000000)⟩⟩, ⟨.polynomial 39, [4, 83, 76], ⟨359, true, (43791/125000)⟩⟩, ⟨.polynomial 65, [81, 14, 76], ⟨149, true, (282807/1000000)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (282807/1000000)⟩, ⟨359, true, (43791/125000)⟩, ⟨278, true, (387903/1000000)⟩, ⟨239, true, (381287/1000000)⟩, ⟨34, true, (43633/125000)⟩, ⟨24, true, (305567/1000000)⟩, ⟨357, true, (20541/125000)⟩, ⟨79, true, (76477/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [48, 15, 42], ⟨469, true, (394973/1000000)⟩⟩, ⟨.polynomial 41, [12, 78, 77], ⟨189, true, (76351/250000)⟩⟩, ⟨.polynomial 66, [33, 40], ⟨234, true, (134619/1000000)⟩⟩, ⟨.polynomial 43, [4, 61], ⟨589, true, (68401/500000)⟩⟩, ⟨.polynomial 74, [44, 60], ⟨678, true, (190127/1000000)⟩⟩, ⟨.polynomial 67, [37], ⟨13, true, (88569/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 28, 101, 107, 20, 51, 52], ⟨467, true, (48761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 93, 50, 106, 27, 95, 28], ⟨468, true, (111683/1000000)⟩⟩]
def state54 : List Endpoint := [⟨468, true, (111683/1000000)⟩, ⟨467, true, (48761/250000)⟩, ⟨13, true, (88569/250000)⟩, ⟨678, true, (190127/1000000)⟩, ⟨589, true, (68401/500000)⟩, ⟨234, true, (134619/1000000)⟩, ⟨189, true, (76351/250000)⟩, ⟨469, true, (394973/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [79, 89, 47, 106, 28, 92, 29], ⟨478, true, (111683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 87, 16, 107, 14, 38, 44], ⟨247, true, (395693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 88, 17, 108, 111, 101, 33], ⟨267, true, (12719/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [78, 21, 102, 105, 113, 5, 43], ⟨16, true, (16027/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 98, 25, 106, 28, 97, 89], ⟨679, true, (103349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [79, 99, 26, 107, 47, 41, 11], ⟨689, true, (4909/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [52, 7, 3, 106, 49, 30], ⟨269, true, (152247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [80, 14, 0, 107, 34, 49], ⟨268, true, (97103/1000000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (97103/1000000)⟩, ⟨269, true, (152247/1000000)⟩, ⟨689, true, (4909/12500)⟩, ⟨679, true, (103349/1000000)⟩, ⟨16, true, (16027/100000)⟩, ⟨267, true, (12719/125000)⟩, ⟨247, true, (395693/1000000)⟩, ⟨478, true, (111683/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨268, true, (97103/1000000)⟩, ⟨269, true, (152247/1000000)⟩, ⟨689, true, (4909/12500)⟩, ⟨679, true, (103349/1000000)⟩, ⟨16, true, (16027/100000)⟩, ⟨267, true, (12719/125000)⟩, ⟨247, true, (395693/1000000)⟩, ⟨478, true, (111683/1000000)⟩, ⟨468, true, (111683/1000000)⟩, ⟨467, true, (48761/250000)⟩, ⟨13, true, (88569/250000)⟩, ⟨678, true, (190127/1000000)⟩, ⟨589, true, (68401/500000)⟩, ⟨234, true, (134619/1000000)⟩, ⟨189, true, (76351/250000)⟩, ⟨469, true, (394973/1000000)⟩, ⟨149, true, (282807/1000000)⟩, ⟨278, true, (387903/1000000)⟩, ⟨239, true, (381287/1000000)⟩, ⟨34, true, (43633/125000)⟩, ⟨346, true, (136497/1000000)⟩, ⟨369, true, (34013/250000)⟩, ⟨356, true, (169103/1000000)⟩, ⟨479, true, (96807/1000000)⟩, ⟨279, true, (163047/1000000)⟩, ⟨129, true, (121443/1000000)⟩, ⟨489, true, (113303/1000000)⟩, ⟨248, true, (123039/1000000)⟩, ⟨18, true, (337311/1000000)⟩, ⟨389, true, (21563/50000)⟩, ⟨245, true, (429369/1000000)⟩, ⟨289, true, (355969/500000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨18, false, (742551/1000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (100874815601/275000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 31, 32, 33, 34, 35, 41, 44, 45, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [41, 15, 1, 68, 69, 64, 29], ⟨368, true, (128961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [42, 24, 25, 7, 70, 65, 30], ⟨378, true, (246009/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 4, 3, 2, 32, 62, 61], ⟨456, true, (24401/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 55, 27, 20, 33, 63, 62], ⟨457, true, (3219/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [38, 56, 65, 2, 14, 32, 76], ⟨17, true, (168409/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [39, 57, 66, 3, 18, 32, 46], ⟨247, false, (575387/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [40, 58, 67, 4, 24, 37], ⟨279, true, (81529/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [40, 64, 65, 3, 26, 83, 17], ⟨37, true, (381181/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (381181/1000000)⟩, ⟨279, true, (81529/500000)⟩, ⟨247, false, (575387/1000000)⟩, ⟨17, true, (168409/1000000)⟩, ⟨457, true, (3219/25000)⟩, ⟨456, true, (24401/100000)⟩, ⟨378, true, (246009/1000000)⟩, ⟨368, true, (128961/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 65, 66, 4, 28, 30, 70], ⟨367, true, (113007/1000000)⟩⟩, ⟨.polynomial 44, [14, 12], ⟨249, true, (711951/1000000)⟩⟩, ⟨.polynomial 45, [15, 13], ⟨289, true, (711951/1000000)⟩⟩, ⟨.polynomial 46, [88, 82, 11], ⟨28, true, (283103/1000000)⟩⟩, ⟨.polynomial 0, [87, 83, 11], ⟨38, true, (314961/1000000)⟩⟩, ⟨.polynomial 48, [87, 8, 70], ⟨15, true, (354409/1000000)⟩⟩, ⟨.polynomial 49, [84, 19, 5], ⟨237, true, (307759/1000000)⟩⟩, ⟨.polynomial 50, [85, 16, 36], ⟨239, true, (381299/1000000)⟩⟩]
def state57 : List Endpoint := [⟨239, true, (381299/1000000)⟩, ⟨237, true, (307759/1000000)⟩, ⟨15, true, (354409/1000000)⟩, ⟨38, true, (314961/1000000)⟩, ⟨28, true, (283103/1000000)⟩, ⟨289, true, (711951/1000000)⟩, ⟨249, true, (711951/1000000)⟩, ⟨367, true, (113007/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 1, [84, 83, 13], ⟨245, true, (43001/100000)⟩⟩, ⟨.polynomial 51, [15, 78, 69], ⟨389, true, (432009/1000000)⟩⟩, ⟨.polynomial 52, [14, 76, 75], ⟨145, true, (7869/25000)⟩⟩, ⟨.polynomial 72, [28, 42, 22], ⟨469, true, (247/625)⟩⟩, ⟨.polynomial 3, [30, 93, 7, 6, 70], ⟨18, true, (337591/1000000)⟩⟩, ⟨.polynomial 6, [99, 10, 9, 46, 61], ⟨29, true, (124129/1000000)⟩⟩, ⟨.polynomial 54, [90, 15, 12, 27, 16], ⟨269, true, (152257/1000000)⟩⟩, ⟨.polynomial 55, [91, 12, 50, 0, 64], ⟨268, true, (48553/500000)⟩⟩]
def state58 : List Endpoint := [⟨268, true, (48553/500000)⟩, ⟨269, true, (152257/1000000)⟩, ⟨29, true, (124129/1000000)⟩, ⟨18, true, (337591/1000000)⟩, ⟨469, true, (247/625)⟩, ⟨145, true, (7869/25000)⟩, ⟨389, true, (432009/1000000)⟩, ⟨245, true, (43001/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 12, [89, 84, 88, 5, 62], ⟨148, true, (30277/200000)⟩⟩, ⟨.polynomial 15, [12, 85, 98, 89, 61], ⟨48, true, (161121/1000000)⟩⟩, ⟨.polynomial 16, [95, 52, 15, 90, 60], ⟨248, true, (123089/1000000)⟩⟩, ⟨.polynomial 75, [91, 39, 9, 87, 63], ⟨489, true, (56739/500000)⟩⟩, ⟨.polynomial 17, [6, 44, 100, 18, 76], ⟨129, true, (6073/50000)⟩⟩, ⟨.polynomial 18, [13, 81, 18, 90, 63], ⟨279, true, (163061/1000000)⟩⟩, ⟨.polynomial 56, [20, 82, 0, 2, 69], ⟨479, true, (96843/1000000)⟩⟩, ⟨.polynomial 57, [97, 26, 12, 23, 96, 105, 68], ⟨47, true, (220531/1000000)⟩⟩]
def state59 : List Endpoint := [⟨47, true, (220531/1000000)⟩, ⟨479, true, (96843/1000000)⟩, ⟨279, true, (163061/1000000)⟩, ⟨129, true, (6073/50000)⟩, ⟨489, true, (56739/500000)⟩, ⟨248, true, (123089/1000000)⟩, ⟨48, true, (161121/1000000)⟩, ⟨148, true, (30277/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 24, [95, 109, 18, 102, 42, 99, 82], ⟨126, true, (68161/500000)⟩⟩, ⟨.polynomial 25, [41, 11, 104, 23, 7, 10, 72], ⟨46, true, (59791/500000)⟩⟩, ⟨.polynomial 26, [92, 23, 41, 5, 9, 4, 75], ⟨178, true, (14927/125000)⟩⟩, ⟨.polynomial 59, [21, 34, 91, 110, 108, 97, 80], ⟨356, true, (33839/200000)⟩⟩, ⟨.polynomial 27, [50, 106, 25, 98, 7, 35, 76], ⟨369, true, (1701/12500)⟩⟩, ⟨.polynomial 73, [106, 17, 19, 105, 21, 45, 76], ⟨346, true, (1093/8000)⟩⟩, ⟨.polynomial 29, [48, 90, 17, 99, 25, 91, 73], ⟨79, true, (153063/1000000)⟩⟩, ⟨.polynomial 70, [115, 91, 113, 21, 31, 51, 83], ⟨357, true, (82251/500000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (82251/500000)⟩, ⟨79, true, (153063/1000000)⟩, ⟨346, true, (1093/8000)⟩, ⟨369, true, (1701/12500)⟩, ⟨356, true, (33839/200000)⟩, ⟨178, true, (14927/125000)⟩, ⟨46, true, (59791/500000)⟩, ⟨126, true, (68161/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨357, true, (82251/500000)⟩, ⟨79, true, (153063/1000000)⟩, ⟨346, true, (1093/8000)⟩, ⟨369, true, (1701/12500)⟩, ⟨356, true, (33839/200000)⟩, ⟨178, true, (14927/125000)⟩, ⟨46, true, (59791/500000)⟩, ⟨126, true, (68161/500000)⟩, ⟨47, true, (220531/1000000)⟩, ⟨479, true, (96843/1000000)⟩, ⟨279, true, (163061/1000000)⟩, ⟨129, true, (6073/50000)⟩, ⟨489, true, (56739/500000)⟩, ⟨248, true, (123089/1000000)⟩, ⟨48, true, (161121/1000000)⟩, ⟨148, true, (30277/200000)⟩, ⟨268, true, (48553/500000)⟩, ⟨269, true, (152257/1000000)⟩, ⟨18, true, (337591/1000000)⟩, ⟨389, true, (432009/1000000)⟩, ⟨245, true, (43001/100000)⟩, ⟨237, true, (307759/1000000)⟩, ⟨15, true, (354409/1000000)⟩, ⟨289, true, (711951/1000000)⟩, ⟨249, true, (711951/1000000)⟩, ⟨247, false, (575387/1000000)⟩, ⟨17, true, (168409/1000000)⟩, ⟨378, true, (246009/1000000)⟩, ⟨679, true, (103349/1000000)⟩, ⟨16, true, (16027/100000)⟩, ⟨267, true, (12719/125000)⟩, ⟨247, true, (395693/1000000)⟩, ⟨478, true, (111683/1000000)⟩, ⟨467, true, (48761/250000)⟩, ⟨678, true, (190127/1000000)⟩, ⟨368, false, (114981/500000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 25, 26, 29, 30, 34, 35, 38, 43, 44, 45, 46, 47, 49, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 30, [78, 6, 69], ⟨24, true, (152791/500000)⟩⟩, ⟨.polynomial 31, [77, 7, 3], ⟨34, true, (349207/1000000)⟩⟩, ⟨.polynomial 35, [73, 19, 5], ⟨239, true, (381337/1000000)⟩⟩, ⟨.polynomial 76, [33, 19, 37], ⟨278, true, (77797/200000)⟩⟩, ⟨.polynomial 39, [4, 66, 60], ⟨359, true, (175251/500000)⟩⟩, ⟨.polynomial 65, [64, 14, 60], ⟨149, true, (282843/1000000)⟩⟩, ⟨.polynomial 71, [39, 15, 34], ⟨469, true, (98809/250000)⟩⟩, ⟨.polynomial 41, [12, 62, 61], ⟨189, true, (38177/125000)⟩⟩]
def state61 : List Endpoint := [⟨189, true, (38177/125000)⟩, ⟨469, true, (98809/250000)⟩, ⟨149, true, (282843/1000000)⟩, ⟨359, true, (175251/500000)⟩, ⟨278, true, (77797/200000)⟩, ⟨239, true, (381337/1000000)⟩, ⟨34, true, (349207/1000000)⟩, ⟨24, true, (152791/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [29, 33], ⟨234, true, (134659/1000000)⟩⟩, ⟨.polynomial 43, [4, 46], ⟨589, true, (13687/100000)⟩⟩, ⟨.polynomial 74, [37, 45], ⟨678, true, (47677/250000)⟩⟩, ⟨.polynomial 67, [33], ⟨13, true, (354409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 28, 84, 90, 20, 43, 44], ⟨467, true, (39033/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 76, 42, 89, 27, 78, 28], ⟨468, true, (111691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 72, 40, 89, 28, 75, 29], ⟨478, true, (111691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [63, 71, 16, 90, 14, 35, 39], ⟨247, true, (395881/1000000)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (395881/1000000)⟩, ⟨478, true, (111691/1000000)⟩, ⟨468, true, (111691/1000000)⟩, ⟨467, true, (39033/200000)⟩, ⟨13, true, (354409/1000000)⟩, ⟨678, true, (47677/250000)⟩, ⟨589, true, (13687/100000)⟩, ⟨234, true, (134659/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 72, 17, 91, 94, 84, 33], ⟨267, true, (20351/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [63, 21, 85, 88, 96, 5, 39], ⟨16, true, (10019/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 81, 25, 89, 28, 80, 73], ⟨679, true, (103351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 82, 26, 90, 42, 38, 11], ⟨689, true, (392901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [45, 7, 3, 89, 44, 30], ⟨269, true, (152261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [65, 14, 0, 90, 34, 44], ⟨268, true, (19423/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 15, 1, 91, 92, 87, 41], ⟨368, true, (129041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 32, 33, 7, 93, 88, 42], ⟨378, true, (12321/50000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (12321/50000)⟩, ⟨368, true, (129041/1000000)⟩, ⟨268, true, (19423/200000)⟩, ⟨269, true, (152261/1000000)⟩, ⟨689, true, (392901/1000000)⟩, ⟨679, true, (103351/1000000)⟩, ⟨16, true, (10019/62500)⟩, ⟨267, true, (20351/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 4, 3, 2, 44, 85, 84], ⟨456, true, (15273/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 79, 35, 21, 45, 86, 85], ⟨457, true, (32207/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [63, 80, 88, 2, 14, 44, 99], ⟨17, true, (168471/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [64, 81, 89, 3, 18, 40, 71], ⟨247, false, (575373/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 82, 90, 4, 25, 51], ⟨279, true, (163067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 87, 88, 3, 27, 106, 17], ⟨37, true, (190649/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [66, 88, 89, 4, 32, 34, 93], ⟨367, true, (28261/250000)⟩⟩, ⟨.polynomial 44, [14, 12], ⟨249, true, (177989/250000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (177989/250000)⟩, ⟨367, true, (28261/250000)⟩, ⟨37, true, (190649/500000)⟩, ⟨279, true, (163067/1000000)⟩, ⟨247, false, (575373/1000000)⟩, ⟨17, true, (168471/1000000)⟩, ⟨457, true, (32207/250000)⟩, ⟨456, true, (15273/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (177989/250000)⟩, ⟨367, true, (28261/250000)⟩, ⟨37, true, (190649/500000)⟩, ⟨279, true, (163067/1000000)⟩, ⟨247, false, (575373/1000000)⟩, ⟨17, true, (168471/1000000)⟩, ⟨457, true, (32207/250000)⟩, ⟨456, true, (15273/62500)⟩, ⟨378, true, (12321/50000)⟩, ⟨368, true, (129041/1000000)⟩, ⟨268, true, (19423/200000)⟩, ⟨269, true, (152261/1000000)⟩, ⟨679, true, (103351/1000000)⟩, ⟨16, true, (10019/62500)⟩, ⟨267, true, (20351/200000)⟩, ⟨247, true, (395881/1000000)⟩, ⟨478, true, (111691/1000000)⟩, ⟨468, true, (111691/1000000)⟩, ⟨467, true, (39033/200000)⟩, ⟨13, true, (354409/1000000)⟩, ⟨678, true, (47677/250000)⟩, ⟨589, true, (13687/100000)⟩, ⟨189, true, (38177/125000)⟩, ⟨149, true, (282843/1000000)⟩, ⟨369, true, (1701/12500)⟩, ⟨479, true, (96843/1000000)⟩, ⟨129, true, (6073/50000)⟩, ⟨489, true, (56739/500000)⟩, ⟨248, true, (123089/1000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨89, false, (10787831313/12500000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 35, 41, 43, 44, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 45, [14, 12], ⟨289, true, (177989/250000)⟩⟩, ⟨.polynomial 46, [71, 65, 11], ⟨28, true, (56623/200000)⟩⟩, ⟨.polynomial 0, [70, 66, 11], ⟨38, true, (315041/1000000)⟩⟩, ⟨.polynomial 48, [70, 8, 53], ⟨15, true, (354471/1000000)⟩⟩, ⟨.polynomial 49, [67, 18, 5], ⟨237, true, (307799/1000000)⟩⟩, ⟨.polynomial 50, [68, 16, 29], ⟨239, true, (381341/1000000)⟩⟩, ⟨.polynomial 1, [67, 66, 13], ⟨245, true, (13449/31250)⟩⟩, ⟨.polynomial 51, [15, 61, 53], ⟨389, true, (21621/50000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (21621/50000)⟩, ⟨245, true, (13449/31250)⟩, ⟨239, true, (381341/1000000)⟩, ⟨237, true, (307799/1000000)⟩, ⟨15, true, (354471/1000000)⟩, ⟨38, true, (315041/1000000)⟩, ⟨28, true, (56623/200000)⟩, ⟨289, true, (177989/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 52, [14, 59, 58], ⟨145, true, (78707/250000)⟩⟩, ⟨.polynomial 72, [27, 34, 21], ⟨469, true, (395359/1000000)⟩⟩, ⟨.polynomial 3, [29, 76, 7, 6, 54], ⟨18, true, (84431/250000)⟩⟩, ⟨.polynomial 6, [82, 10, 9, 37, 47], ⟨29, true, (124137/1000000)⟩⟩, ⟨.polynomial 54, [73, 15, 12, 26, 16], ⟨269, true, (76133/500000)⟩⟩, ⟨.polynomial 55, [74, 12, 41, 0, 50], ⟨268, true, (24279/250000)⟩⟩, ⟨.polynomial 12, [72, 67, 71, 5, 48], ⟨148, true, (151399/1000000)⟩⟩, ⟨.polynomial 15, [12, 68, 81, 72, 47], ⟨48, true, (161137/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (161137/1000000)⟩, ⟨148, true, (151399/1000000)⟩, ⟨268, true, (24279/250000)⟩, ⟨269, true, (76133/500000)⟩, ⟨29, true, (124137/1000000)⟩, ⟨18, true, (84431/250000)⟩, ⟨469, true, (395359/1000000)⟩, ⟨145, true, (78707/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 16, [78, 43, 15, 73, 46], ⟨248, true, (30779/250000)⟩⟩, ⟨.polynomial 75, [74, 38, 9, 70, 49], ⟨489, true, (56787/500000)⟩⟩, ⟨.polynomial 17, [6, 41, 83, 18, 60], ⟨129, true, (121469/1000000)⟩⟩, ⟨.polynomial 18, [13, 65, 18, 73, 49], ⟨279, true, (40767/250000)⟩⟩, ⟨.polynomial 56, [20, 66, 0, 2, 55], ⟨479, true, (48431/500000)⟩⟩, ⟨.polynomial 57, [80, 26, 12, 23, 79, 88, 54], ⟨47, true, (27577/125000)⟩⟩, ⟨.polynomial 24, [78, 92, 18, 85, 41, 82, 66], ⟨126, true, (136343/1000000)⟩⟩, ⟨.polynomial 25, [40, 11, 87, 23, 7, 10, 58], ⟨46, true, (119589/1000000)⟩⟩]
def state67 : List Endpoint := [⟨46, true, (119589/1000000)⟩, ⟨126, true, (136343/1000000)⟩, ⟨47, true, (27577/125000)⟩, ⟨479, true, (48431/500000)⟩, ⟨279, true, (40767/250000)⟩, ⟨129, true, (121469/1000000)⟩, ⟨489, true, (56787/500000)⟩, ⟨248, true, (30779/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 26, [75, 23, 40, 5, 9, 4, 61], ⟨178, true, (119423/1000000)⟩⟩, ⟨.polynomial 27, [47, 88, 24, 80, 6, 34, 61], ⟨369, true, (4253/31250)⟩⟩, ⟨.polynomial 73, [88, 16, 18, 87, 20, 43, 61], ⟨346, true, (68347/500000)⟩⟩, ⟨.polynomial 29, [46, 73, 16, 81, 24, 74, 58], ⟨79, true, (38279/250000)⟩⟩, ⟨.polynomial 70, [97, 74, 95, 20, 30, 49, 67], ⟨357, true, (32919/200000)⟩⟩, ⟨.polynomial 30, [99, 5, 90], ⟨24, true, (305589/1000000)⟩⟩, ⟨.polynomial 31, [98, 6, 3], ⟨34, true, (349283/1000000)⟩⟩, ⟨.polynomial 35, [94, 18, 5], ⟨239, true, (190681/500000)⟩⟩]
def state68 : List Endpoint := [⟨239, true, (190681/500000)⟩, ⟨34, true, (349283/1000000)⟩, ⟨24, true, (305589/1000000)⟩, ⟨357, true, (32919/200000)⟩, ⟨79, true, (38279/250000)⟩, ⟨346, true, (68347/500000)⟩, ⟨369, true, (4253/31250)⟩, ⟨178, true, (119423/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨239, true, (190681/500000)⟩, ⟨34, true, (349283/1000000)⟩, ⟨24, true, (305589/1000000)⟩, ⟨357, true, (32919/200000)⟩, ⟨79, true, (38279/250000)⟩, ⟨178, true, (119423/1000000)⟩, ⟨126, true, (136343/1000000)⟩, ⟨47, true, (27577/125000)⟩, ⟨479, true, (48431/500000)⟩, ⟨279, true, (40767/250000)⟩, ⟨129, true, (121469/1000000)⟩, ⟨248, true, (30779/250000)⟩, ⟨48, true, (161137/1000000)⟩, ⟨148, true, (151399/1000000)⟩, ⟨268, true, (24279/250000)⟩, ⟨269, true, (76133/500000)⟩, ⟨18, true, (84431/250000)⟩, ⟨389, true, (21621/50000)⟩, ⟨245, true, (13449/31250)⟩, ⟨237, true, (307799/1000000)⟩, ⟨15, true, (354471/1000000)⟩, ⟨289, true, (177989/250000)⟩, ⟨249, true, (177989/250000)⟩, ⟨247, false, (575373/1000000)⟩, ⟨17, true, (168471/1000000)⟩, ⟨679, true, (103351/1000000)⟩, ⟨16, true, (10019/62500)⟩, ⟨267, true, (20351/200000)⟩, ⟨247, true, (395881/1000000)⟩, ⟨478, true, (111691/1000000)⟩, ⟨467, true, (39033/200000)⟩, ⟨678, true, (47677/250000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 27, 28, 31, 32, 36, 37, 44, 45, 46, 47, 48, 50, 52, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [27, 14, 31], ⟨278, true, (389579/1000000)⟩⟩, ⟨.polynomial 39, [4, 56, 50], ⟨359, true, (70119/200000)⟩⟩, ⟨.polynomial 65, [54, 10, 50], ⟨149, true, (141431/500000)⟩⟩, ⟨.polynomial 71, [33, 11, 28], ⟨469, true, (197689/500000)⟩⟩, ⟨.polynomial 41, [9, 52, 51], ⟨189, true, (305423/1000000)⟩⟩, ⟨.polynomial 66, [24, 28], ⟨234, true, (134681/1000000)⟩⟩, ⟨.polynomial 43, [4, 39], ⟨589, true, (136907/1000000)⟩⟩, ⟨.polynomial 67, [27], ⟨13, true, (354471/1000000)⟩⟩]
def state69 : List Endpoint := [⟨13, true, (354471/1000000)⟩, ⟨589, true, (136907/1000000)⟩, ⟨234, true, (134681/1000000)⟩, ⟨189, true, (305423/1000000)⟩, ⟨469, true, (197689/500000)⟩, ⟨149, true, (141431/500000)⟩, ⟨359, true, (70119/200000)⟩, ⟨278, true, (389579/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 22, 72, 78, 15, 36, 37], ⟨467, true, (19523/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 65, 35, 77, 21, 66, 22], ⟨468, true, (6981/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [52, 61, 34, 77, 22, 64, 23], ⟨478, true, (6981/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [52, 60, 15, 78, 13, 29, 33], ⟨247, true, (24749/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 61, 16, 79, 82, 72, 27], ⟨267, true, (25439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 69, 19, 76, 22, 68, 61], ⟨679, true, (12919/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 70, 20, 77, 35, 31, 9], ⟨689, true, (392999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 6, 2, 76, 37, 24], ⟨269, true, (38067/250000)⟩⟩]
def state70 : List Endpoint := [⟨269, true, (38067/250000)⟩, ⟨689, true, (392999/1000000)⟩, ⟨679, true, (12919/125000)⟩, ⟨267, true, (25439/250000)⟩, ⟨247, true, (24749/62500)⟩, ⟨478, true, (6981/62500)⟩, ⟨468, true, (6981/62500)⟩, ⟨467, true, (19523/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [55, 12, 0, 77, 27, 37], ⟨268, true, (97121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 13, 1, 78, 79, 74, 34], ⟨368, true, (25817/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 26, 27, 6, 80, 75, 35], ⟨378, true, (123323/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 4, 3, 2, 37, 73, 72], ⟨456, true, (122283/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 67, 29, 19, 38, 74, 73], ⟨457, true, (128867/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [54, 68, 76, 2, 13, 37, 86], ⟨17, true, (337/2000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [55, 69, 77, 3, 16, 33, 61], ⟨247, false, (287683/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [56, 70, 78, 4, 23, 44], ⟨279, true, (2548/15625)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (2548/15625)⟩, ⟨247, false, (287683/500000)⟩, ⟨17, true, (337/2000)⟩, ⟨457, true, (128867/1000000)⟩, ⟨456, true, (122283/500000)⟩, ⟨378, true, (123323/500000)⟩, ⟨368, true, (25817/200000)⟩, ⟨268, true, (97121/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨279, true, (2548/15625)⟩, ⟨247, false, (287683/500000)⟩, ⟨17, true, (337/2000)⟩, ⟨457, true, (128867/1000000)⟩, ⟨456, true, (122283/500000)⟩, ⟨378, true, (123323/500000)⟩, ⟨368, true, (25817/200000)⟩, ⟨268, true, (97121/1000000)⟩, ⟨679, true, (12919/125000)⟩, ⟨267, true, (25439/250000)⟩, ⟨247, true, (24749/62500)⟩, ⟨478, true, (6981/62500)⟩, ⟨468, true, (6981/62500)⟩, ⟨13, true, (354471/1000000)⟩, ⟨589, true, (136907/1000000)⟩, ⟨189, true, (305423/1000000)⟩, ⟨149, true, (141431/500000)⟩, ⟨34, true, (349283/1000000)⟩, ⟨129, true, (121469/1000000)⟩, ⟨248, true, (30779/250000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨138, false, (3364568147429/5500000000000)⟩, ⟨358, false, (320485743143/687500000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (162076798673/200000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨345, true, (19043/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (169350458053/343750000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 19, 21, 25, 34, 35, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 36, 37, 3, 17, 53, 13], ⟨37, true, (381359/1000000)⟩⟩, ⟨.polynomial 44, [10, 9], ⟨249, true, (355979/500000)⟩⟩, ⟨.polynomial 45, [11, 10], ⟨289, true, (355979/500000)⟩⟩, ⟨.polynomial 46, [57, 51, 10], ⟨28, true, (283121/1000000)⟩⟩, ⟨.polynomial 0, [56, 52, 10], ⟨38, true, (63017/200000)⟩⟩, ⟨.polynomial 48, [56, 7, 41], ⟨15, true, (709/2000)⟩⟩, ⟨.polynomial 1, [51, 50, 10], ⟨245, true, (215283/500000)⟩⟩, ⟨.polynomial 51, [12, 46, 39], ⟨389, true, (216323/500000)⟩⟩]
def state72 : List Endpoint := [⟨389, true, (216323/500000)⟩, ⟨245, true, (215283/500000)⟩, ⟨15, true, (709/2000)⟩, ⟨38, true, (63017/200000)⟩, ⟨28, true, (283121/1000000)⟩, ⟨289, true, (355979/500000)⟩, ⟨249, true, (355979/500000)⟩, ⟨37, true, (381359/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 52, [11, 45, 44], ⟨145, true, (314867/1000000)⟩⟩, ⟨.polynomial 3, [22, 59, 4, 3, 39], ⟨18, true, (33779/100000)⟩⟩, ⟨.polynomial 6, [65, 7, 6, 28, 36], ⟨29, true, (124141/1000000)⟩⟩, ⟨.polynomial 54, [56, 11, 9, 20, 12], ⟨269, true, (152271/1000000)⟩⟩, ⟨.polynomial 55, [57, 9, 31, 0, 39], ⟨268, true, (48561/500000)⟩⟩, ⟨.polynomial 15, [8, 51, 63, 54, 36], ⟨48, true, (32229/200000)⟩⟩, ⟨.polynomial 75, [55, 28, 6, 52, 37], ⟨489, true, (56813/500000)⟩⟩, ⟨.polynomial 17, [4, 31, 64, 13, 44], ⟨129, true, (121473/1000000)⟩⟩]
def state73 : List Endpoint := [⟨129, true, (121473/1000000)⟩, ⟨489, true, (56813/500000)⟩, ⟨48, true, (32229/200000)⟩, ⟨268, true, (48561/500000)⟩, ⟨269, true, (152271/1000000)⟩, ⟨29, true, (124141/1000000)⟩, ⟨18, true, (33779/100000)⟩, ⟨145, true, (314867/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 56, [14, 48, 16, 1, 41], ⟨479, true, (96873/1000000)⟩⟩, ⟨.polynomial 57, [60, 19, 8, 16, 59, 68, 41], ⟨47, true, (220661/1000000)⟩⟩, ⟨.polynomial 25, [30, 7, 66, 16, 4, 6, 43], ⟨46, true, (119593/1000000)⟩⟩, ⟨.polynomial 27, [34, 66, 16, 59, 3, 25, 45], ⟨369, true, (17013/125000)⟩⟩, ⟨.polynomial 29, [33, 52, 10, 59, 15, 53, 42], ⟨79, true, (76571/500000)⟩⟩, ⟨.polynomial 30, [75, 2, 66], ⟨24, true, (305593/1000000)⟩⟩, ⟨.polynomial 63, [76, 70, 9], ⟨28, true, (141561/500000)⟩⟩, ⟨.polynomial 77, [74, 2, 57], ⟨59, true, (169571/500000)⟩⟩]
def state74 : List Endpoint := [⟨59, true, (169571/500000)⟩, ⟨28, true, (141561/500000)⟩, ⟨24, true, (305593/1000000)⟩, ⟨79, true, (76571/500000)⟩, ⟨369, true, (17013/125000)⟩, ⟨46, true, (119593/1000000)⟩, ⟨47, true, (220661/1000000)⟩, ⟨479, true, (96873/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨59, true, (169571/500000)⟩, ⟨28, true, (141561/500000)⟩, ⟨24, true, (305593/1000000)⟩, ⟨79, true, (76571/500000)⟩, ⟨369, true, (17013/125000)⟩, ⟨47, true, (220661/1000000)⟩, ⟨479, true, (96873/1000000)⟩, ⟨268, true, (48561/500000)⟩, ⟨269, true, (152271/1000000)⟩, ⟨145, true, (314867/1000000)⟩, ⟨389, true, (216323/500000)⟩, ⟨245, true, (215283/500000)⟩, ⟨15, true, (709/2000)⟩, ⟨38, true, (63017/200000)⟩, ⟨289, true, (355979/500000)⟩, ⟨249, true, (355979/500000)⟩, ⟨279, true, (2548/15625)⟩, ⟨247, false, (287683/500000)⟩, ⟨247, true, (24749/62500)⟩, ⟨478, true, (6981/62500)⟩, ⟨389, false, (3429357056801/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨28, false, (88599687827/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 11, 12, 15, 16, 17, 18, 19, 21, 22, 24, 25, 34, 35, 45, 51, 52, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 35, [36, 8, 4], ⟨239, true, (3051/8000)⟩⟩, ⟨.polynomial 65, [30, 7, 26], ⟨149, true, (282873/1000000)⟩⟩, ⟨.polynomial 67, [14], ⟨13, true, (709/2000)⟩⟩, ⟨.polynomial 78, [12], ⟨134, false, (685133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [27, 11, 41, 45, 9, 22, 23], ⟨467, true, (97633/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [27, 31, 8, 44, 7, 16, 20], ⟨247, true, (9901/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [28, 32, 9, 45, 47, 39, 14], ⟨267, true, (101757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [24, 2, 0, 41, 22, 23], ⟨269, true, (9517/62500)⟩⟩]
def state75 : List Endpoint := [⟨269, true, (9517/62500)⟩, ⟨267, true, (101757/1000000)⟩, ⟨247, true, (9901/25000)⟩, ⟨467, true, (97633/500000)⟩, ⟨134, false, (685133/1000000)⟩, ⟨13, true, (709/2000)⟩, ⟨149, true, (282873/1000000)⟩, ⟨239, true, (3051/8000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [29, 14, 24, 2, 43, 40, 18], ⟨378, true, (24677/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [29, 33, 39, 0, 8, 23], ⟨279, true, (81537/500000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (81537/500000)⟩, ⟨378, true, (24677/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-141561/500000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-63017/200000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-709/2000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-169571/500000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-3051/8000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-355979/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-216323/500000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((685133/1000000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((685133/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-9517/62500),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-81537/500000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor33 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-282873/1000000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (141561/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((141561/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (63017/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((63017/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (709/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((709/2000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (169571/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((169571/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (3051/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((3051/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (355979/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((355979/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (216323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((216323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (685133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((685133/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (314867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((314867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (9517/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((9517/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (81537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((81537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨149, true, (282873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((282873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((221043/1000000),(205123/500000)), ((146189/1000000),(75469/200000)), ((60321/100000),(79673/100000)), ((47849/100000),(702651/1000000)), ((60321/100000),(79673/100000)), ((131739/200000),(857203/1000000)), ((317703/1000000),(549349/1000000)), ((6951/40000),(316863/1000000)), ((154267/500000),(65649/125000)), ((6519/10000),(840919/1000000)), ((868539/1000000),1), ((61283/250000),(2118143/5500000)), ((146189/1000000),(11707/31250)), ((437029/500000),1)]

def box0 : Box := [((23673/125000),(90257/200000)), ((136387/1000000),(239453/500000)), ((266921/500000),(105957/125000)), ((425257/1000000),(100639/125000)), ((54361/100000),(105957/125000)), ((151899/250000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((416731/500000),1), ((196153/1000000),(2118143/5500000)), ((136387/1000000),(429281/1000000)), ((809619/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(128733/1000000)⟩, ⟨1,0,true,(23673/125000)⟩, ⟨2,1,true,(136387/1000000)⟩, ⟨3,11,true,(196153/1000000)⟩, ⟨4,5,true,(151899/250000)⟩, ⟨5,4,true,(54361/100000)⟩, ⟨5,12,false,(429281/1000000)⟩, ⟨6,12,true,(136387/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((23673/125000),(90257/200000)), ((136387/1000000),(95757/250000)), ((266921/500000),(5233/6250)), ((425257/1000000),(75023/100000)), ((54361/100000),(105957/125000)), ((151899/250000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((169669/200000),1), ((196153/1000000),(2118143/5500000)), ((136387/1000000),(429281/1000000)), ((412197/500000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(466281/1000000)⟩, ⟨8,1,false,(95757/250000)⟩, ⟨8,10,true,(169669/200000)⟩, ⟨8,13,true,(412197/500000)⟩, ⟨9,2,false,(847281/1000000)⟩, ⟨10,2,false,(5233/6250)⟩, ⟨11,3,false,(18821/25000)⟩, ⟨12,3,false,(75023/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((23673/125000),(90257/200000)), ((136387/1000000),(95757/250000)), ((266921/500000),(5233/6250)), ((425257/1000000),(75023/100000)), ((54361/100000),(105957/125000)), ((151899/250000),(13582/15625)), ((288659/1000000),(150621/250000)), ((132687/1000000),(108711/250000)), ((299461/1000000),(298101/500000)), ((147079/250000),(13582/15625)), ((169669/200000),1), ((196153/1000000),(2118143/5500000)), ((136387/1000000),(429281/1000000)), ((412197/500000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(13582/15625)⟩, ⟨14,7,true,(132687/1000000)⟩, ⟨15,6,false,(150621/250000)⟩, ⟨16,6,true,(288659/1000000)⟩, ⟨17,9,false,(13582/15625)⟩, ⟨18,8,true,(299461/1000000)⟩, ⟨19,9,true,(147079/250000)⟩, ⟨20,8,false,(298101/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((23673/125000),(90257/200000)), ((136387/1000000),(95757/250000)), ((54361/100000),(416077/500000)), ((107687/250000),(75023/100000)), ((54361/100000),(416077/500000)), ((151899/250000),(173267/200000)), ((288659/1000000),(150621/250000)), ((132687/1000000),(67837/200000)), ((299461/1000000),(298101/500000)), ((147079/250000),(13582/15625)), ((169669/200000),1), ((196153/1000000),(2118143/5500000)), ((6869/50000),(429281/1000000)), ((412197/500000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(67837/200000)⟩, ⟨22,2,true,(54361/100000)⟩, ⟨22,4,false,(5233/6250)⟩, ⟨23,3,true,(107687/250000)⟩, ⟨24,2,false,(416077/500000)⟩, ⟨25,4,false,(416077/500000)⟩, ⟨26,5,false,(173267/200000)⟩, ⟨27,12,true,(6869/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((219801/1000000),(43837/100000)), ((143843/1000000),(95757/250000)), ((72069/125000),(416077/500000)), ((107811/250000),(75023/100000)), ((72069/125000),(416077/500000)), ((151899/250000),(173267/200000)), ((288659/1000000),(150621/250000)), ((132687/1000000),(67837/200000)), ((299461/1000000),(298101/500000)), ((147079/250000),(13582/15625)), ((169669/200000),1), ((196153/1000000),(2118143/5500000)), ((6869/50000),(429281/1000000)), ((412197/500000),1)]
def cutGroup4 : List Cut := [⟨28,1,true,(6869/50000)⟩, ⟨29,3,true,(107811/250000)⟩, ⟨30,2,true,(548307/1000000)⟩, ⟨31,0,false,(43837/100000)⟩, ⟨31,4,true,(72069/125000)⟩, ⟨32,2,true,(72069/125000)⟩, ⟨1,0,true,(219801/1000000)⟩, ⟨2,1,true,(143843/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((219801/1000000),(43837/100000)), ((143843/1000000),(189179/500000)), ((72069/125000),(823091/1000000)), ((107811/250000),(75023/100000)), ((72069/125000),(416077/500000)), ((645803/1000000),(173267/200000)), ((288659/1000000),(150621/250000)), ((132687/1000000),(67837/200000)), ((299461/1000000),(298101/500000)), ((147079/250000),(13582/15625)), ((855801/1000000),1), ((112269/500000),(2118143/5500000)), ((143843/1000000),(99367/250000)), ((415787/500000),1)]
def cutGroup5 : List Cut := [⟨3,11,true,(112269/500000)⟩, ⟨4,5,true,(645803/1000000)⟩, ⟨5,12,false,(99367/250000)⟩, ⟨6,12,true,(143843/1000000)⟩, ⟨8,1,false,(189179/500000)⟩, ⟨8,10,true,(855801/1000000)⟩, ⟨8,13,true,(415787/500000)⟩, ⟨9,2,false,(823091/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((219801/1000000),(43837/100000)), ((143843/1000000),(189179/500000)), ((72069/125000),(823091/1000000)), ((444163/1000000),(714019/1000000)), ((72069/125000),(416077/500000)), ((645803/1000000),(864887/1000000)), ((59223/200000),(36579/62500)), ((34229/250000),(67837/200000)), ((299461/1000000),(298101/500000)), ((147079/250000),(864887/1000000)), ((855801/1000000),1), ((112269/500000),(2118143/5500000)), ((143843/1000000),(99367/250000)), ((84853/100000),1)]
def cutGroup6 : List Cut := [⟨9,3,true,(444163/1000000)⟩, ⟨11,3,false,(714019/1000000)⟩, ⟨33,13,true,(84853/100000)⟩, ⟨13,5,false,(864887/1000000)⟩, ⟨14,7,true,(34229/250000)⟩, ⟨15,6,false,(36579/62500)⟩, ⟨16,6,true,(59223/200000)⟩, ⟨17,9,false,(864887/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((219801/1000000),(43837/100000)), ((143843/1000000),(189179/500000)), ((72069/125000),(823091/1000000)), ((444163/1000000),(714019/1000000)), ((72069/125000),(416077/500000)), ((645803/1000000),(864887/1000000)), ((303773/1000000),(36579/62500)), ((154679/1000000),(329601/1000000)), ((306917/1000000),(69223/125000)), ((619313/1000000),(53173/62500)), ((855801/1000000),1), ((112269/500000),(2118143/5500000)), ((143843/1000000),(99367/250000)), ((84853/100000),1)]
def cutGroup7 : List Cut := [⟨34,9,false,(53173/62500)⟩, ⟨18,8,true,(306917/1000000)⟩, ⟨19,9,true,(77323/125000)⟩, ⟨20,8,false,(69223/125000)⟩, ⟨20,9,true,(619313/1000000)⟩, ⟨35,7,true,(154679/1000000)⟩, ⟨21,7,false,(329601/1000000)⟩, ⟨36,6,true,(303773/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((219801/1000000),(21033/50000)), ((145177/1000000),(189179/500000)), ((72069/125000),(810003/1000000)), ((444163/1000000),(714019/1000000)), ((601471/1000000),(810003/1000000)), ((645803/1000000),(430197/500000)), ((303773/1000000),(36579/62500)), ((154679/1000000),(329601/1000000)), ((306917/1000000),(69223/125000)), ((619313/1000000),(53173/62500)), ((855801/1000000),1), ((112269/500000),(2118143/5500000)), ((145177/1000000),(99367/250000)), ((84853/100000),1)]
def cutGroup8 : List Cut := [⟨22,4,false,(823091/1000000)⟩, ⟨24,2,false,(810003/1000000)⟩, ⟨25,4,false,(810003/1000000)⟩, ⟨26,5,false,(430197/500000)⟩, ⟨27,12,true,(145177/1000000)⟩, ⟨28,1,true,(145177/1000000)⟩, ⟨31,0,false,(21033/50000)⟩, ⟨31,4,true,(601471/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((221043/1000000),(21033/50000)), ((7273/50000),(75469/200000)), ((601471/1000000),(810003/1000000)), ((444163/1000000),(714019/1000000)), ((601471/1000000),(810003/1000000)), ((131739/200000),(430197/500000)), ((303773/1000000),(36579/62500)), ((154679/1000000),(329601/1000000)), ((306917/1000000),(69223/125000)), ((619313/1000000),(53173/62500)), ((855801/1000000),1), ((61283/250000),(2118143/5500000)), ((7273/50000),(11707/31250)), ((84853/100000),1)]
def cutGroup9 : List Cut := [⟨32,2,true,(601471/1000000)⟩, ⟨1,0,true,(221043/1000000)⟩, ⟨2,1,true,(7273/50000)⟩, ⟨3,11,true,(61283/250000)⟩, ⟨4,5,true,(131739/200000)⟩, ⟨5,12,false,(11707/31250)⟩, ⟨6,12,true,(7273/50000)⟩, ⟨8,1,false,(75469/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((221043/1000000),(21033/50000)), ((7273/50000),(75469/200000)), ((601471/1000000),(400829/500000)), ((47849/100000),(702651/1000000)), ((601471/1000000),(810003/1000000)), ((131739/200000),(172011/200000)), ((303773/1000000),(36579/62500)), ((154679/1000000),(329601/1000000)), ((306917/1000000),(69223/125000)), ((619313/1000000),(53173/62500)), ((868539/1000000),1), ((61283/250000),(2118143/5500000)), ((7273/50000),(11707/31250)), ((437029/500000),1)]
def cutGroup10 : List Cut := [⟨8,10,true,(428709/500000)⟩, ⟨9,2,false,(400829/500000)⟩, ⟨9,3,true,(47849/100000)⟩, ⟨9,10,true,(868539/1000000)⟩, ⟨11,3,false,(702651/1000000)⟩, ⟨33,5,false,(10751/12500)⟩, ⟨33,13,true,(437029/500000)⟩, ⟨13,5,false,(172011/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((221043/1000000),(21033/50000)), ((7273/50000),(75469/200000)), ((601471/1000000),(400829/500000)), ((47849/100000),(702651/1000000)), ((601471/1000000),(810003/1000000)), ((131739/200000),(172011/200000)), ((317703/1000000),(549349/1000000)), ((6951/40000),(316863/1000000)), ((154267/500000),(65649/125000)), ((6519/10000),(840919/1000000)), ((868539/1000000),1), ((61283/250000),(2118143/5500000)), ((7273/50000),(11707/31250)), ((437029/500000),1)]
def cutGroup11 : List Cut := [⟨15,6,false,(549349/1000000)⟩, ⟨34,9,false,(840919/1000000)⟩, ⟨18,8,true,(154267/500000)⟩, ⟨19,9,true,(6519/10000)⟩, ⟨20,8,false,(65649/125000)⟩, ⟨35,7,true,(6951/40000)⟩, ⟨21,7,false,(316863/1000000)⟩, ⟨36,6,true,(317703/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((221043/1000000),(205123/500000)), ((146189/1000000),(75469/200000)), ((601471/1000000),(79673/100000)), ((47849/100000),(702651/1000000)), ((60321/100000),(79673/100000)), ((131739/200000),(857203/1000000)), ((317703/1000000),(549349/1000000)), ((6951/40000),(316863/1000000)), ((154267/500000),(65649/125000)), ((6519/10000),(840919/1000000)), ((868539/1000000),1), ((61283/250000),(2118143/5500000)), ((146189/1000000),(11707/31250)), ((437029/500000),1)]
def cutGroup12 : List Cut := [⟨22,4,false,(400829/500000)⟩, ⟨24,2,false,(79673/100000)⟩, ⟨25,4,false,(79673/100000)⟩, ⟨26,5,false,(857203/1000000)⟩, ⟨27,12,true,(146189/1000000)⟩, ⟨28,1,true,(146189/1000000)⟩, ⟨31,0,false,(205123/500000)⟩, ⟨31,4,true,(60321/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨32,2,true,(60321/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_bounds p hbox hs hstate76


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8510717147/31250000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-2202130831/25000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-161006031223/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-1197015063423/5500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((15371548307/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-290292553947/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((810710101/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-187006209867/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((32711098001/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1447990439179/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-48567312691/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3491759519/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2212823566197/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-991988267991/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-69704002961/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((328066145151/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-14893200209/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨138, false, (629679544013/1100000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨349, false, (717916262671/1000000000000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨128, false, (8670081271017/11000000000000)⟩, ⟨259, false, (650541/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨124, false, (104326149709/125000000000)⟩, ⟨245, false, (63513102171/100000000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨235, false, (650541/1000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨45, false, (62366239513/100000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨34, false, (12864276713/20000000000)⟩, ⟨28, false, (223614821831/550000000000)⟩, ⟨24, false, (20823342589/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨158, true, (4496709959283/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (62926020627/200000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (212419750959/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (28343735029/250000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (60321/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (13121996531/50000000000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨345, true, (20327/100000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (89445289519/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23627821771/40000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (558954560091/1375000000000)⟩, ⟨69, true, (161006031223/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (7135723287/20000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨34, true, (37633760487/100000000000)⟩, ⟨29, true, (63888832481/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (15507363291/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((15507363291/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (2555088237/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((2555088237/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (9697594593/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((9697594593/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (3150380832003/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3150380832003/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (629679544013/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((629679544013/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (39679/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((39679/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (79673/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((79673/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (717916262671/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((717916262671/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (39679/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((39679/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (853811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((853811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8670081271017/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8670081271017/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (650541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((650541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (853811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((853811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (104326149709/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((104326149709/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (63513102171/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((63513102171/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (557645696823/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((557645696823/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (650541/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((650541/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (775435453179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((775435453179/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (1988/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((1988/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (506743465737/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((506743465737/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (39597481/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((39597481/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (741321080517/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((741321080517/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (62366239513/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((62366239513/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (351713211721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((351713211721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (21729833459/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((21729833459/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (39597481/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((39597481/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (79673/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((79673/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12864276713/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12864276713/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (223614821831/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((223614821831/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (20823342589/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((20823342589/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (4496709959283/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4496709959283/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (62926020627/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-62926020627/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (212419750959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-212419750959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (28343735029/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-28343735029/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (60321/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-60321/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (13121996531/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-13121996531/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (10302405407/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-10302405407/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (20327/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-20327/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (89445289519/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-89445289519/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23627821771/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23627821771/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (558954560091/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-558954560091/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (161006031223/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-161006031223/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2900603575833/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2900603575833/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7135723287/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7135723287/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (60321/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-60321/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (37633760487/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-37633760487/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (63888832481/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-63888832481/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (247210292903/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-247210292903/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(1,[13, 368]), (-1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (-1,[578, 29]), (1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 0 2 8 9
def clause : Clause := [[(-1,[28, 579]), (-1,[289, 57]), (1,[89, 257]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 1 8
def clause : Clause := [[(-1,[13, 789]), (1,[138, 79]), (-1,[18, 379]), (-1,[38, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(1,[35, 78]), (-1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,3,5,7,8⟩
def clause : Clause := [[(-1,[359, 789]), (-1,[379, 589]), (1,[389, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 7 0 4 6 8
def clause : Clause := [[(1,[46, 278]), (-1,[468, 27]), (-1,[68, 247]), (-1,[48, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,3,4,8⟩
def clause : Clause := [[(-1,[237, 478]), (-1,[247, 378]), (1,[278, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 6 0 4 1 7
def clause : Clause := [[(-1,[14, 267]), (-1,[147, 26]), (-1,[17, 246]), (1,[47, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (1,[178, 469]), (-1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (1,[357, 89]), (-1,[57, 389]), (-1,[37, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,3,8,9)
def clause : Clause := [[(1,[38]), (1,[89]), (-1,[39]), (-1,[389])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (1,[368]), (-1,[138]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(-1,[36, 389]), (-1,[38, 369]), (1,[39, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(1,[26, 467]), (-1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(-1,[27, 457]), (1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(1,[467, 259]), (-1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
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
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by simpa [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 71, 64], ⟨368, false, (3267/15625)⟩⟩, ⟨.polynomial 1, [72, 64, 45], ⟨39, true, (173503/500000)⟩⟩, ⟨.polynomial 2, [59, 56, 42], ⟨245, true, (398419/1000000)⟩⟩, ⟨.polynomial 3, [51, 45, 38], ⟨349, true, (448439/1000000)⟩⟩, ⟨.polynomial 4, [47, 46, 34], ⟨389, true, (149687/500000)⟩⟩, ⟨.polynomial 4, [8, 47, 35], ⟨378, false, (386797/1000000)⟩⟩, ⟨.polynomial 5, [7, 43, 37], ⟨479, false, (44563/200000)⟩⟩, ⟨.polynomial 6, [79, 73, 77, 75, 33], ⟨18, true, (14119/50000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (14119/50000)⟩, ⟨479, false, (44563/200000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨389, true, (149687/500000)⟩, ⟨349, true, (448439/1000000)⟩, ⟨245, true, (398419/1000000)⟩, ⟨39, true, (173503/500000)⟩, ⟨368, false, (3267/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 72, 79, 74, 32], ⟨56, true, (26613/100000)⟩⟩, ⟨.polynomial 8, [81, 73, 80, 1, 33], ⟨16, true, (132143/1000000)⟩⟩, ⟨.polynomial 9, [81, 72, 8, 74, 34], ⟨69, true, (177371/1000000)⟩⟩, ⟨.polynomial 10, [69, 65, 68, 66, 25], ⟨126, true, (151979/1000000)⟩⟩, ⟨.polynomial 11, [69, 65, 68, 66, 26], ⟨269, true, (17809/125000)⟩⟩, ⟨.polynomial 12, [86, 60, 83, 63, 40], ⟨358, true, (87693/500000)⟩⟩, ⟨.polynomial 13, [88, 59, 85, 63, 39], ⟨346, true, (16357/100000)⟩⟩, ⟨.polynomial 14, [88, 60, 86, 61, 40], ⟨356, true, (110681/500000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (110681/500000)⟩, ⟨346, true, (16357/100000)⟩, ⟨358, true, (87693/500000)⟩, ⟨269, true, (17809/125000)⟩, ⟨126, true, (151979/1000000)⟩, ⟨69, true, (177371/1000000)⟩, ⟨16, true, (132143/1000000)⟩, ⟨56, true, (26613/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 2, 86, 62, 42], ⟨138, true, (272649/1000000)⟩⟩, ⟨.polynomial 16, [88, 0, 87, 62, 42], ⟨368, true, (5061/50000)⟩⟩, ⟨.polynomial 17, [67, 57, 65, 59, 26], ⟨148, true, (93063/500000)⟩⟩, ⟨.polynomial 18, [66, 57, 15, 58, 27], ⟨489, true, (63451/500000)⟩⟩, ⟨.polynomial 19, [93, 53, 87, 66, 40], ⟨357, true, (110681/500000)⟩⟩, ⟨.polynomial 20, [90, 54, 88, 62, 41], ⟨457, true, (58329/500000)⟩⟩, ⟨.polynomial 21, [89, 54, 88, 55, 42], ⟨578, true, (6871/40000)⟩⟩, ⟨.polynomial 22, [2, 53, 65, 0, 17], ⟨579, true, (23631/250000)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (23631/250000)⟩, ⟨578, true, (6871/40000)⟩, ⟨457, true, (58329/500000)⟩, ⟨357, true, (110681/500000)⟩, ⟨489, true, (63451/500000)⟩, ⟨148, true, (93063/500000)⟩, ⟨368, true, (5061/50000)⟩, ⟨138, true, (272649/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [94, 63, 90, 71, 29], ⟨48, true, (189/1000)⟩⟩, ⟨.polynomial 24, [85, 5, 76, 72, 28], ⟨248, true, (66641/500000)⟩⟩, ⟨.polynomial 25, [101, 62, 91, 82, 47], ⟨129, true, (135153/1000000)⟩⟩, ⟨.polynomial 26, [86, 57, 78, 69, 30], ⟨279, true, (157977/1000000)⟩⟩, ⟨.polynomial 27, [84, 58, 0, 8, 37], ⟨479, true, (1548/15625)⟩⟩, ⟨.polynomial 28, [0, 102, 71, 98, 25, 96, 48], ⟨347, true, (26571/100000)⟩⟩, ⟨.polynomial 29, [60, 103, 25, 97, 72, 96, 49], ⟨378, true, (131217/500000)⟩⟩, ⟨.polynomial 30, [0, 96, 61, 103, 73, 23, 34], ⟨17, true, (26751/200000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (26751/200000)⟩, ⟨378, true, (131217/500000)⟩, ⟨347, true, (26571/100000)⟩, ⟨479, true, (1548/15625)⟩, ⟨279, true, (157977/1000000)⟩, ⟨129, true, (135153/1000000)⟩, ⟨248, true, (66641/500000)⟩, ⟨48, true, (189/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [81, 96, 13, 103, 79, 22, 36], ⟨46, true, (27079/200000)⟩⟩, ⟨.polynomial 32, [30, 97, 87, 8, 90, 99, 61], ⟨456, true, (255001/1000000)⟩⟩, ⟨.polynomial 33, [25, 8, 98, 31, 100, 91, 63], ⟨568, true, (116763/500000)⟩⟩, ⟨.polynomial 34, [107, 89, 80, 114, 106, 90, 51], ⟨16, true, (3479/25000)⟩⟩, ⟨.polynomial 35, [103, 87, 13, 111, 102, 8, 47], ⟨78, true, (261021/1000000)⟩⟩, ⟨.polynomial 36, [73, 98, 10, 22, 93, 82, 50], ⟨369, true, (33727/250000)⟩⟩, ⟨.polynomial 37, [114, 14, 89, 105, 113, 15, 55], ⟨257, true, (36387/250000)⟩⟩, ⟨.polynomial 38, [25, 3, 105, 84, 109, 73, 65], ⟨168, true, (202371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨168, true, (202371/1000000)⟩, ⟨257, true, (36387/250000)⟩, ⟨369, true, (33727/250000)⟩, ⟨78, true, (261021/1000000)⟩, ⟨16, true, (3479/25000)⟩, ⟨568, true, (116763/500000)⟩, ⟨456, true, (255001/1000000)⟩, ⟨46, true, (27079/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [79, 8, 106, 77, 15, 73, 62], ⟨178, true, (126771/1000000)⟩⟩, ⟨.polynomial 40, [113, 71, 33, 83, 111, 72, 45], ⟨79, true, (136531/1000000)⟩⟩, ⟨.polynomial 41, [119, 9, 99], ⟨24, true, (64279/200000)⟩⟩, ⟨.polynomial 42, [114, 10, 28], ⟨34, true, (78393/200000)⟩⟩, ⟨.polynomial 43, [115, 8, 89], ⟨13, true, (8129/25000)⟩⟩, ⟨.polynomial 44, [116, 109, 27], ⟨38, true, (14361/50000)⟩⟩, ⟨.polynomial 45, [117, 35, 8], ⟨39, true, (405279/1000000)⟩⟩, ⟨.polynomial 46, [114, 15, 80], ⟨15, true, (63951/200000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (63951/200000)⟩, ⟨39, true, (405279/1000000)⟩, ⟨38, true, (14361/50000)⟩, ⟨13, true, (8129/25000)⟩, ⟨34, true, (78393/200000)⟩, ⟨24, true, (64279/200000)⟩, ⟨79, true, (136531/1000000)⟩, ⟨178, true, (126771/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨15, true, (63951/200000)⟩, ⟨39, true, (405279/1000000)⟩, ⟨38, true, (14361/50000)⟩, ⟨13, true, (8129/25000)⟩, ⟨34, true, (78393/200000)⟩, ⟨24, true, (64279/200000)⟩, ⟨79, true, (136531/1000000)⟩, ⟨178, true, (126771/1000000)⟩, ⟨168, true, (202371/1000000)⟩, ⟨257, true, (36387/250000)⟩, ⟨369, true, (33727/250000)⟩, ⟨78, true, (261021/1000000)⟩, ⟨568, true, (116763/500000)⟩, ⟨456, true, (255001/1000000)⟩, ⟨46, true, (27079/200000)⟩, ⟨17, true, (26751/200000)⟩, ⟨378, true, (131217/500000)⟩, ⟨347, true, (26571/100000)⟩, ⟨479, true, (1548/15625)⟩, ⟨279, true, (157977/1000000)⟩, ⟨129, true, (135153/1000000)⟩, ⟨248, true, (66641/500000)⟩, ⟨48, true, (189/1000)⟩, ⟨579, true, (23631/250000)⟩, ⟨578, true, (6871/40000)⟩, ⟨457, true, (58329/500000)⟩, ⟨357, true, (110681/500000)⟩, ⟨148, true, (93063/500000)⟩, ⟨356, true, (110681/500000)⟩, ⟨269, true, (17809/125000)⟩, ⟨126, true, (151979/1000000)⟩, ⟨56, true, (26613/100000)⟩, ⟨18, true, (14119/50000)⟩, ⟨479, false, (44563/200000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨138, false, (629679544013/1100000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨349, false, (717916262671/1000000000000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨128, false, (8670081271017/11000000000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨124, false, (104326149709/125000000000)⟩, ⟨245, false, (63513102171/100000000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨235, false, (650541/1000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨34, false, (12864276713/20000000000)⟩, ⟨28, false, (223614821831/550000000000)⟩, ⟨24, false, (20823342589/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨158, true, (4496709959283/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (60321/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨345, true, (20327/100000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23627821771/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 35, 36, 39, 40, 41, 42, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 85, 86, 87, 90, 93, 94, 95, 97, 98, 99, 100, 102, 104, 105, 106, 108, 109, 112, 113, 114, 115, 119, 121, 124, 125, 126, 127] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [11, 6, 64], ⟨89, true, (61319/125000)⟩⟩, ⟨.polynomial 48, [85, 80, 29], ⟨235, true, (203681/500000)⟩⟩, ⟨.polynomial 49, [86, 32, 74], ⟨123, true, (337979/1000000)⟩⟩, ⟨.polynomial 50, [87, 32, 13], ⟨239, true, (18519/50000)⟩⟩, ⟨.polynomial 51, [85, 83, 17], ⟨245, true, (441001/1000000)⟩⟩, ⟨.polynomial 52, [84, 83, 17], ⟨258, true, (209763/500000)⟩⟩, ⟨.polynomial 53, [15, 25, 29], ⟨259, true, (398049/1000000)⟩⟩, ⟨.polynomial 54, [24, 78, 25], ⟨349, true, (228891/500000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (228891/500000)⟩, ⟨259, true, (398049/1000000)⟩, ⟨258, true, (209763/500000)⟩, ⟨245, true, (441001/1000000)⟩, ⟨239, true, (18519/50000)⟩, ⟨123, true, (337979/1000000)⟩, ⟨235, true, (203681/500000)⟩, ⟨89, true, (61319/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [34, 79, 31], ⟨359, true, (204443/500000)⟩⟩, ⟨.polynomial 56, [25, 80, 73], ⟨389, true, (224217/500000)⟩⟩, ⟨.polynomial 57, [35, 78, 77], ⟨145, true, (151329/500000)⟩⟩, ⟨.polynomial 58, [79, 29, 76], ⟨149, true, (17817/62500)⟩⟩, ⟨.polynomial 59, [19, 77, 76], ⟨189, true, (312771/1000000)⟩⟩, ⟨.polynomial 60, [11, 62], ⟨234, true, (3089/20000)⟩⟩, ⟨.polynomial 61, [5, 53], ⟨589, true, (179943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 96, 29, 107, 17, 98, 89], ⟨368, true, (7981/62500)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (7981/62500)⟩, ⟨589, true, (179943/1000000)⟩, ⟨234, true, (3089/20000)⟩, ⟨189, true, (312771/1000000)⟩, ⟨149, true, (17817/62500)⟩, ⟨145, true, (151329/500000)⟩, ⟨389, true, (224217/500000)⟩, ⟨359, true, (204443/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [76, 44, 47, 105, 19, 16], ⟨16, true, (9121/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [76, 89, 0, 106, 21, 92], ⟨346, true, (83219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 90, 1, 107, 40, 92, 45], ⟨468, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,4, true⟩, [77, 3, 104, 108, 23, 41], ⟨46, true, (136753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [78, 4, 105, 109, 21, 19], ⟨69, true, (21087/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,8, true⟩, [79, 5, 106, 110, 83, 104], ⟨268, false, (7731/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [80, 6, 107, 111, 22, 95, 88], ⟨156, true, (101859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [81, 7, 108, 112, 111, 49, 47], ⟨567, true, (70879/500000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (70879/500000)⟩, ⟨156, true, (101859/250000)⟩, ⟨268, false, (7731/40000)⟩, ⟨69, true, (21087/100000)⟩, ⟨46, true, (136753/1000000)⟩, ⟨468, true, (63851/500000)⟩, ⟨346, true, (83219/500000)⟩, ⟨16, true, (9121/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [79, 91, 39, 112, 116, 103, 54], ⟨267, true, (103821/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [80, 92, 40, 113, 29, 101, 100], ⟨347, true, (295113/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [81, 93, 41, 114, 48, 96, 53], ⟨478, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [81, 50, 33, 115, 32, 22, 107], ⟨247, true, (211001/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [82, 51, 34, 116, 119, 22, 105], ⟨278, true, (6141/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [80, 57, 108, 113, 122, 32, 29], ⟨16, true, (31721/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [80, 102, 60, 114, 25, 106, 19], ⟨456, true, (64873/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 103, 61, 115, 111, 23, 19], ⟨469, true, (400339/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (400339/1000000)⟩, ⟨456, true, (64873/250000)⟩, ⟨16, true, (31721/200000)⟩, ⟨278, true, (6141/15625)⟩, ⟨247, true, (211001/500000)⟩, ⟨478, true, (63851/500000)⟩, ⟨347, true, (295113/1000000)⟩, ⟨267, true, (103821/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 104, 62, 116, 51, 103, 97], ⟨679, true, (25959/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 105, 63, 117, 110, 23, 20], ⟨689, true, (206661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [83, 3, 113, 115, 114, 27], ⟨269, true, (4997/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [82, 3, 0, 116, 56, 112], ⟨268, true, (50277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [83, 4, 1, 117, 119, 110, 26], ⟨368, true, (26343/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 55, 56, 9, 120, 111, 27], ⟨378, true, (10747/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 4, 3, 2, 33, 108, 107], ⟨456, true, (32683/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [84, 103, 58, 10, 34, 109, 108], ⟨457, true, (26181/200000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (26181/200000)⟩, ⟨456, true, (32683/125000)⟩, ⟨378, true, (10747/40000)⟩, ⟨368, true, (26343/200000)⟩, ⟨268, true, (50277/500000)⟩, ⟨269, true, (4997/31250)⟩, ⟨689, true, (206661/500000)⟩, ⟨679, true, (25959/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨457, true, (26181/200000)⟩, ⟨456, true, (32683/125000)⟩, ⟨378, true, (10747/40000)⟩, ⟨368, true, (26343/200000)⟩, ⟨268, true, (50277/500000)⟩, ⟨269, true, (4997/31250)⟩, ⟨689, true, (206661/500000)⟩, ⟨679, true, (25959/250000)⟩, ⟨16, true, (31721/200000)⟩, ⟨247, true, (211001/500000)⟩, ⟨478, true, (63851/500000)⟩, ⟨347, true, (295113/1000000)⟩, ⟨267, true, (103821/1000000)⟩, ⟨567, true, (70879/500000)⟩, ⟨156, true, (101859/250000)⟩, ⟨268, false, (7731/40000)⟩, ⟨69, true, (21087/100000)⟩, ⟨46, true, (136753/1000000)⟩, ⟨468, true, (63851/500000)⟩, ⟨346, true, (83219/500000)⟩, ⟨589, true, (179943/1000000)⟩, ⟨234, true, (3089/20000)⟩, ⟨189, true, (312771/1000000)⟩, ⟨149, true, (17817/62500)⟩, ⟨145, true, (151329/500000)⟩, ⟨359, true, (204443/500000)⟩, ⟨239, true, (18519/50000)⟩, ⟨123, true, (337979/1000000)⟩, ⟨13, true, (8129/25000)⟩, ⟨34, true, (78393/200000)⟩, ⟨24, true, (64279/200000)⟩, ⟨178, true, (126771/1000000)⟩, ⟨168, true, (202371/1000000)⟩, ⟨369, true, (33727/250000)⟩, ⟨479, true, (1548/15625)⟩, ⟨129, true, (135153/1000000)⟩, ⟨248, true, (66641/500000)⟩, ⟨48, true, (189/1000)⟩, ⟨578, true, (6871/40000)⟩, ⟨357, true, (110681/500000)⟩, ⟨356, true, (110681/500000)⟩, ⟨56, true, (26613/100000)⟩, ⟨18, true, (14119/50000)⟩, ⟨479, false, (44563/200000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨138, false, (629679544013/1100000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨349, false, (717916262671/1000000000000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨128, false, (8670081271017/11000000000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨124, false, (104326149709/125000000000)⟩, ⟨245, false, (63513102171/100000000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨34, false, (12864276713/20000000000)⟩, ⟨28, false, (223614821831/550000000000)⟩, ⟨24, false, (20823342589/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨345, true, (20327/100000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23627821771/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 36, 37, 43, 44, 45, 47, 48, 50, 58, 60, 61, 62, 64, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 34, 79, 11, 27, 87, 35], ⟨127, true, (111077/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,3, true⟩, [50, 74, 80, 3, 68, 67], ⟨37, false, (107831/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,4, true⟩, [51, 75, 81, 4, 31, 39, 67], ⟨47, false, (6348/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [52, 76, 82, 5, 31, 45, 94], ⟨17, true, (161441/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [53, 77, 83, 6, 25, 40, 61], ⟨247, false, (529843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [54, 78, 84, 7, 93, 60], ⟨278, false, (28073/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 79, 85, 8, 32, 90], ⟨279, true, (86407/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 5,9, false⟩, [56, 80, 86, 9, 32, 27], ⟨579, true, (95603/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (95603/1000000)⟩, ⟨279, true, (86407/500000)⟩, ⟨278, false, (28073/50000)⟩, ⟨247, false, (529843/1000000)⟩, ⟨17, true, (161441/1000000)⟩, ⟨47, false, (6348/15625)⟩, ⟨37, false, (107831/200000)⟩, ⟨127, true, (111077/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 83, 84, 8, 38, 106, 105], ⟨27, true, (166383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 84, 85, 9, 26, 50, 17], ⟨67, true, (167467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 85, 86, 10, 29, 50, 90], ⟨367, true, (26341/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 85, 45, 87, 29, 43, 17], ⟨678, true, (52693/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [58, 85, 86, 43, 36, 90, 89], ⟨457, true, (33073/250000)⟩⟩, ⟨.polynomial 62, [25, 20], ⟨249, true, (714507/1000000)⟩⟩, ⟨.polynomial 63, [26, 21], ⟨289, true, (714507/1000000)⟩⟩, ⟨.polynomial 64, [111, 32, 101], ⟨24, true, (322753/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (322753/1000000)⟩, ⟨289, true, (714507/1000000)⟩, ⟨249, true, (714507/1000000)⟩, ⟨457, true, (33073/250000)⟩, ⟨678, true, (52693/250000)⟩, ⟨367, true, (26341/200000)⟩, ⟨67, true, (167467/1000000)⟩, ⟨27, true, (166383/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [112, 106, 20], ⟨28, true, (143277/500000)⟩⟩, ⟨.polynomial 66, [111, 34, 36], ⟨34, true, (396191/1000000)⟩⟩, ⟨.polynomial 67, [112, 26, 98], ⟨13, true, (68921/200000)⟩⟩, ⟨.polynomial 68, [113, 9, 8], ⟨37, true, (98043/250000)⟩⟩, ⟨.polynomial 0, [114, 110, 23], ⟨38, true, (63543/200000)⟩⟩, ⟨.polynomial 1, [115, 37, 54], ⟨39, true, (219389/500000)⟩⟩, ⟨.polynomial 69, [115, 18, 97], ⟨15, true, (347441/1000000)⟩⟩, ⟨.polynomial 70, [112, 35, 12], ⟨237, true, (164263/500000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (164263/500000)⟩, ⟨15, true, (347441/1000000)⟩, ⟨39, true, (219389/500000)⟩, ⟨38, true, (63543/200000)⟩, ⟨37, true, (98043/250000)⟩, ⟨13, true, (68921/200000)⟩, ⟨34, true, (396191/1000000)⟩, ⟨28, true, (143277/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [113, 29, 57], ⟨239, true, (96953/250000)⟩⟩, ⟨.polynomial 2, [111, 110, 26], ⟨245, true, (55933/125000)⟩⟩, ⟨.polynomial 72, [38, 30, 14], ⟨278, true, (415147/1000000)⟩⟩, ⟨.polynomial 73, [66, 106, 19], ⟨359, true, (81993/200000)⟩⟩, ⟨.polynomial 4, [30, 107, 101], ⟨389, true, (18187/40000)⟩⟩, ⟨.polynomial 74, [16, 105, 104], ⟨145, true, (79573/250000)⟩⟩, ⟨.polynomial 6, [11, 122, 9, 7, 99], ⟨18, true, (5729/15625)⟩⟩, ⟨.polynomial 75, [11, 123, 10, 124, 100], ⟨78, true, (296677/1000000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (296677/1000000)⟩, ⟨18, true, (5729/15625)⟩, ⟨145, true, (79573/250000)⟩, ⟨389, true, (18187/40000)⟩, ⟨359, true, (81993/200000)⟩, ⟨278, true, (415147/1000000)⟩, ⟨245, true, (55933/125000)⟩, ⟨239, true, (96953/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [13, 122, 126, 1, 99], ⟨16, true, (2616/15625)⟩⟩, ⟨.polynomial 76, [130, 18, 16, 68, 89], ⟨29, true, (66721/500000)⟩⟩, ⟨.polynomial 77, [121, 46, 120, 33, 29], ⟨126, true, (77369/500000)⟩⟩, ⟨.polynomial 78, [121, 28, 21, 47, 30], ⟨269, true, (85169/500000)⟩⟩, ⟨.polynomial 79, [122, 21, 72, 0, 93], ⟨268, true, (3263/31250)⟩⟩, ⟨.polynomial 12, [132, 118, 16, 120, 107], ⟨358, true, (187621/1000000)⟩⟩, ⟨.polynomial 13, [20, 118, 132, 120, 106], ⟨346, true, (167213/1000000)⟩⟩, ⟨.polynomial 80, [60, 117, 13, 120, 93], ⟨248, true, (141077/1000000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (141077/1000000)⟩, ⟨346, true, (167213/1000000)⟩, ⟨358, true, (187621/1000000)⟩, ⟨268, true, (3263/31250)⟩, ⟨269, true, (85169/500000)⟩, ⟨126, true, (77369/500000)⟩, ⟨29, true, (66721/500000)⟩, ⟨16, true, (2616/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨248, true, (141077/1000000)⟩, ⟨346, true, (167213/1000000)⟩, ⟨358, true, (187621/1000000)⟩, ⟨268, true, (3263/31250)⟩, ⟨269, true, (85169/500000)⟩, ⟨126, true, (77369/500000)⟩, ⟨29, true, (66721/500000)⟩, ⟨16, true, (2616/15625)⟩, ⟨78, true, (296677/1000000)⟩, ⟨18, true, (5729/15625)⟩, ⟨145, true, (79573/250000)⟩, ⟨389, true, (18187/40000)⟩, ⟨359, true, (81993/200000)⟩, ⟨278, true, (415147/1000000)⟩, ⟨245, true, (55933/125000)⟩, ⟨239, true, (96953/250000)⟩, ⟨237, true, (164263/500000)⟩, ⟨15, true, (347441/1000000)⟩, ⟨39, true, (219389/500000)⟩, ⟨38, true, (63543/200000)⟩, ⟨13, true, (68921/200000)⟩, ⟨24, true, (322753/1000000)⟩, ⟨289, true, (714507/1000000)⟩, ⟨249, true, (714507/1000000)⟩, ⟨457, true, (33073/250000)⟩, ⟨27, true, (166383/1000000)⟩, ⟨278, false, (28073/50000)⟩, ⟨247, false, (529843/1000000)⟩, ⟨47, false, (6348/15625)⟩, ⟨37, false, (107831/200000)⟩, ⟨368, true, (26343/200000)⟩, ⟨689, true, (206661/500000)⟩, ⟨679, true, (25959/250000)⟩, ⟨247, true, (211001/500000)⟩, ⟨478, true, (63851/500000)⟩, ⟨347, true, (295113/1000000)⟩, ⟨267, true, (103821/1000000)⟩, ⟨567, true, (70879/500000)⟩, ⟨156, true, (101859/250000)⟩, ⟨268, false, (7731/40000)⟩, ⟨468, true, (63851/500000)⟩, ⟨589, true, (179943/1000000)⟩, ⟨189, true, (312771/1000000)⟩, ⟨149, true, (17817/62500)⟩, ⟨369, true, (33727/250000)⟩, ⟨578, true, (6871/40000)⟩, ⟨357, true, (110681/500000)⟩, ⟨356, true, (110681/500000)⟩, ⟨56, true, (26613/100000)⟩, ⟨479, false, (44563/200000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨138, false, (629679544013/1100000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨128, false, (8670081271017/11000000000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨124, false, (104326149709/125000000000)⟩, ⟨245, false, (63513102171/100000000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨28, false, (223614821831/550000000000)⟩, ⟨24, false, (20823342589/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 31, 34, 35, 37, 38, 43, 46, 47, 49, 50, 51, 52, 53, 54, 55, 58, 60, 62, 63, 73, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [86, 82, 85, 10, 59], ⟨148, true, (39067/200000)⟩⟩, ⟨.polynomial 81, [21, 11, 18, 87, 59], ⟨14, true, (5661/15625)⟩⟩, ⟨.polynomial 82, [97, 33, 93, 46, 53], ⟨69, true, (121923/500000)⟩⟩, ⟨.polynomial 83, [19, 80, 16, 86, 53], ⟨279, true, (35761/200000)⟩⟩, ⟨.polynomial 84, [37, 81, 0, 38, 30], ⟨479, true, (13821/125000)⟩⟩, ⟨.polynomial 23, [24, 87, 98, 90, 62], ⟨48, true, (99037/500000)⟩⟩, ⟨.polynomial 85, [91, 47, 17, 88, 63], ⟨489, true, (74371/500000)⟩⟩, ⟨.polynomial 25, [13, 50, 99, 30, 77], ⟨129, true, (2819/20000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (2819/20000)⟩, ⟨489, true, (74371/500000)⟩, ⟨48, true, (99037/500000)⟩, ⟨479, true, (13821/125000)⟩, ⟨279, true, (35761/200000)⟩, ⟨69, true, (121923/500000)⟩, ⟨14, true, (5661/15625)⟩, ⟨148, true, (39067/200000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [23, 85, 30, 91, 63], ⟨279, true, (178973/1000000)⟩⟩, ⟨.polynomial 86, [21, 86, 92, 50, 64], ⟨579, true, (47889/500000)⟩⟩, ⟨.polynomial 29, [87, 106, 21, 104, 93, 103, 78], ⟨378, true, (58187/200000)⟩⟩, ⟨.polynomial 29, [61, 79, 22, 105, 94, 104, 107], ⟨789, false, (173531/1000000)⟩⟩, ⟨.polynomial 87, [89, 60, 43, 106, 44, 105, 80], ⟨678, true, (232761/1000000)⟩⟩, ⟨.polynomial 30, [2, 105, 90, 33, 96, 22, 68], ⟨17, true, (162717/1000000)⟩⟩, ⟨.polynomial 32, [28, 105, 101, 8, 102, 107, 89], ⟨456, true, (53659/200000)⟩⟩, ⟨.polynomial 88, [103, 23, 51, 9, 48, 106, 90], ⟨467, true, (214971/1000000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (214971/1000000)⟩, ⟨456, true, (53659/200000)⟩, ⟨17, true, (162717/1000000)⟩, ⟨678, true, (232761/1000000)⟩, ⟨789, false, (173531/1000000)⟩, ⟨378, true, (58187/200000)⟩, ⟨579, true, (47889/500000)⟩, ⟨279, true, (178973/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [56, 41, 107, 49, 10, 52, 42], ⟨46, true, (144369/1000000)⟩⟩, ⟨.polynomial 90, [97, 39, 51, 9, 16, 8, 79], ⟨178, true, (139853/1000000)⟩⟩, ⟨.polynomial 91, [60, 108, 40, 102, 10, 48, 79], ⟨369, true, (36191/250000)⟩⟩, ⟨.polynomial 92, [117, 14, 111, 52, 25, 99, 47], ⟨129, true, (152457/1000000)⟩⟩, ⟨.polynomial 93, [40, 15, 112, 55, 38, 100, 48], ⟨139, true, (13089/50000)⟩⟩, ⟨.polynomial 94, [42, 11, 44, 115, 27, 45, 91], ⟨257, true, (38787/250000)⟩⟩, ⟨.polynomial 38, [24, 29, 115, 106, 41, 60, 96], ⟨168, true, (263461/1000000)⟩⟩, ⟨.polynomial 95, [119, 5, 40, 12, 43, 68, 81], ⟨78, true, (76763/250000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (76763/250000)⟩, ⟨168, true, (263461/1000000)⟩, ⟨257, true, (38787/250000)⟩, ⟨139, true, (13089/50000)⟩, ⟨129, true, (152457/1000000)⟩, ⟨369, true, (36191/250000)⟩, ⟨178, true, (139853/1000000)⟩, ⟨46, true, (144369/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [44, 101, 33, 107, 43, 102, 80], ⟨79, true, (167171/1000000)⟩⟩, ⟨.polynomial 41, [122, 8, 113], ⟨24, true, (330369/1000000)⟩⟩, ⟨.polynomial 42, [121, 9, 27], ⟨34, true, (202291/500000)⟩⟩, ⟨.polynomial 43, [122, 34, 111], ⟨13, true, (22089/62500)⟩⟩, ⟨.polynomial 45, [123, 25, 9], ⟨39, true, (48161/100000)⟩⟩, ⟨.polynomial 46, [123, 15, 108], ⟨15, true, (348717/1000000)⟩⟩, ⟨.polynomial 47, [6, 5, 107], ⟨89, true, (567223/1000000)⟩⟩, ⟨.polynomial 49, [121, 36, 115], ⟨123, true, (170369/500000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (170369/500000)⟩, ⟨89, true, (567223/1000000)⟩, ⟨15, true, (348717/1000000)⟩, ⟨39, true, (48161/100000)⟩, ⟨13, true, (22089/62500)⟩, ⟨34, true, (202291/500000)⟩, ⟨24, true, (330369/1000000)⟩, ⟨79, true, (167171/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨123, true, (170369/500000)⟩, ⟨89, true, (567223/1000000)⟩, ⟨15, true, (348717/1000000)⟩, ⟨39, true, (48161/100000)⟩, ⟨13, true, (22089/62500)⟩, ⟨34, true, (202291/500000)⟩, ⟨24, true, (330369/1000000)⟩, ⟨79, true, (167171/1000000)⟩, ⟨168, true, (263461/1000000)⟩, ⟨257, true, (38787/250000)⟩, ⟨139, true, (13089/50000)⟩, ⟨129, true, (152457/1000000)⟩, ⟨369, true, (36191/250000)⟩, ⟨178, true, (139853/1000000)⟩, ⟨46, true, (144369/1000000)⟩, ⟨467, true, (214971/1000000)⟩, ⟨456, true, (53659/200000)⟩, ⟨678, true, (232761/1000000)⟩, ⟨789, false, (173531/1000000)⟩, ⟨378, true, (58187/200000)⟩, ⟨579, true, (47889/500000)⟩, ⟨279, true, (178973/1000000)⟩, ⟨489, true, (74371/500000)⟩, ⟨48, true, (99037/500000)⟩, ⟨479, true, (13821/125000)⟩, ⟨14, true, (5661/15625)⟩, ⟨148, true, (39067/200000)⟩, ⟨248, true, (141077/1000000)⟩, ⟨268, true, (3263/31250)⟩, ⟨269, true, (85169/500000)⟩, ⟨126, true, (77369/500000)⟩, ⟨16, true, (2616/15625)⟩, ⟨18, true, (5729/15625)⟩, ⟨145, true, (79573/250000)⟩, ⟨237, true, (164263/500000)⟩, ⟨38, true, (63543/200000)⟩, ⟨289, true, (714507/1000000)⟩, ⟨249, true, (714507/1000000)⟩, ⟨27, true, (166383/1000000)⟩, ⟨278, false, (28073/50000)⟩, ⟨247, false, (529843/1000000)⟩, ⟨37, false, (107831/200000)⟩, ⟨679, true, (25959/250000)⟩, ⟨267, true, (103821/1000000)⟩, ⟨567, true, (70879/500000)⟩, ⟨268, false, (7731/40000)⟩, ⟨578, true, (6871/40000)⟩, ⟨357, true, (110681/500000)⟩, ⟨356, true, (110681/500000)⟩, ⟨56, true, (26613/100000)⟩, ⟨479, false, (44563/200000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨128, false, (8670081271017/11000000000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨124, false, (104326149709/125000000000)⟩, ⟨245, false, (63513102171/100000000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨24, false, (20823342589/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 35, 36, 37, 39, 41, 42, 48, 51, 54, 55, 57, 58, 59, 61, 64, 68, 69, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [89, 29, 12], ⟨239, true, (204051/500000)⟩⟩, ⟨.polynomial 51, [88, 87, 17], ⟨245, true, (90859/200000)⟩⟩, ⟨.polynomial 96, [32, 30, 10], ⟨128, true, (104523/200000)⟩⟩, ⟨.polynomial 97, [46, 31, 20], ⟨278, true, (220499/500000)⟩⟩, ⟨.polynomial 55, [51, 86, 24], ⟨359, true, (20507/50000)⟩⟩, ⟨.polynomial 56, [24, 87, 81], ⟨389, true, (95387/200000)⟩⟩, ⟨.polynomial 98, [21, 30, 48], ⟨469, true, (687/1600)⟩⟩, ⟨.polynomial 99, [51, 27, 49], ⟨569, true, (85343/250000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (85343/250000)⟩, ⟨469, true, (687/1600)⟩, ⟨389, true, (95387/200000)⟩, ⟨359, true, (20507/50000)⟩, ⟨278, true, (220499/500000)⟩, ⟨128, true, (104523/200000)⟩, ⟨245, true, (90859/200000)⟩, ⟨239, true, (204051/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [21, 85, 84], ⟨189, true, (325853/1000000)⟩⟩, ⟨.polynomial 100, [13, 50], ⟨17, true, (167157/1000000)⟩⟩, ⟨.polynomial 101, [44, 50], ⟨234, true, (39593/250000)⟩⟩, ⟨.polynomial 61, [6, 67], ⟨589, true, (36099/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 99, 26, 108, 47, 100, 96], ⟨368, true, (16643/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [86, 96, 44, 107, 18, 98], ⟨346, true, (168753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 97, 45, 108, 37, 98, 40], ⟨468, true, (8191/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [87, 2, 105, 109, 18, 16], ⟨69, true, (49377/200000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (49377/200000)⟩, ⟨468, true, (8191/62500)⟩, ⟨346, true, (168753/1000000)⟩, ⟨368, true, (16643/125000)⟩, ⟨589, true, (36099/200000)⟩, ⟨234, true, (39593/250000)⟩, ⟨17, true, (167157/1000000)⟩, ⟨189, true, (325853/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 3, 106, 110, 107, 26, 7], ⟨169, true, (9377/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [86, 95, 7, 110, 40, 98, 43], ⟨478, true, (8191/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [86, 38, 25, 111, 24, 16, 55], ⟨247, true, (1767/4000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [87, 39, 26, 112, 115, 105, 48], ⟨267, true, (107193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [88, 40, 27, 113, 34, 36, 13], ⟨467, true, (59389/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 104, 51, 110, 42, 103, 98], ⟨679, true, (107337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 105, 52, 111, 58, 16, 13], ⟨689, true, (27037/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [87, 39, 109, 110, 120, 48, 25], ⟨16, true, (42469/250000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (42469/250000)⟩, ⟨689, true, (27037/62500)⟩, ⟨679, true, (107337/1000000)⟩, ⟨467, true, (59389/250000)⟩, ⟨267, true, (107193/1000000)⟩, ⟨247, true, (1767/4000)⟩, ⟨478, true, (8191/62500)⟩, ⟨169, true, (9377/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [64, 3, 4, 111, 30, 62], ⟨26, true, (96041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [65, 4, 5, 112, 62, 46], ⟨269, true, (87983/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [66, 5, 6, 113, 89, 105], ⟨146, false, (251471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [67, 6, 7, 114, 89, 77], ⟨469, false, (285161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [68, 7, 8, 115, 89, 54, 41], ⟨168, false, (426319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,8, false⟩, [69, 8, 9, 116, 68, 11], ⟨678, false, (322807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [70, 9, 10, 117, 90, 52, 48], ⟨689, false, (531579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [93, 24, 5, 118, 58, 67], ⟨268, true, (106901/1000000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (106901/1000000)⟩, ⟨689, false, (531579/1000000)⟩, ⟨678, false, (322807/1000000)⟩, ⟨168, false, (426319/1000000)⟩, ⟨469, false, (285161/500000)⟩, ⟨146, false, (251471/500000)⟩, ⟨269, true, (87983/500000)⟩, ⟨26, true, (96041/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨268, true, (106901/1000000)⟩, ⟨689, false, (531579/1000000)⟩, ⟨678, false, (322807/1000000)⟩, ⟨168, false, (426319/1000000)⟩, ⟨469, false, (285161/500000)⟩, ⟨146, false, (251471/500000)⟩, ⟨269, true, (87983/500000)⟩, ⟨26, true, (96041/1000000)⟩, ⟨16, true, (42469/250000)⟩, ⟨689, true, (27037/62500)⟩, ⟨679, true, (107337/1000000)⟩, ⟨467, true, (59389/250000)⟩, ⟨267, true, (107193/1000000)⟩, ⟨247, true, (1767/4000)⟩, ⟨478, true, (8191/62500)⟩, ⟨169, true, (9377/50000)⟩, ⟨69, true, (49377/200000)⟩, ⟨468, true, (8191/62500)⟩, ⟨346, true, (168753/1000000)⟩, ⟨589, true, (36099/200000)⟩, ⟨234, true, (39593/250000)⟩, ⟨189, true, (325853/1000000)⟩, ⟨569, true, (85343/250000)⟩, ⟨469, true, (687/1600)⟩, ⟨389, true, (95387/200000)⟩, ⟨278, true, (220499/500000)⟩, ⟨128, true, (104523/200000)⟩, ⟨245, true, (90859/200000)⟩, ⟨239, true, (204051/500000)⟩, ⟨123, true, (170369/500000)⟩, ⟨89, true, (567223/1000000)⟩, ⟨39, true, (48161/100000)⟩, ⟨13, true, (22089/62500)⟩, ⟨34, true, (202291/500000)⟩, ⟨24, true, (330369/1000000)⟩, ⟨168, true, (263461/1000000)⟩, ⟨257, true, (38787/250000)⟩, ⟨139, true, (13089/50000)⟩, ⟨129, true, (152457/1000000)⟩, ⟨369, true, (36191/250000)⟩, ⟨178, true, (139853/1000000)⟩, ⟨46, true, (144369/1000000)⟩, ⟨279, true, (178973/1000000)⟩, ⟨48, true, (99037/500000)⟩, ⟨479, true, (13821/125000)⟩, ⟨248, true, (141077/1000000)⟩, ⟨18, true, (5729/15625)⟩, ⟨145, true, (79573/250000)⟩, ⟨289, true, (714507/1000000)⟩, ⟨278, false, (28073/50000)⟩, ⟨567, true, (70879/500000)⟩, ⟨268, false, (7731/40000)⟩, ⟨578, true, (6871/40000)⟩, ⟨356, true, (110681/500000)⟩, ⟨56, true, (26613/100000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (247210292903/1000000000000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 53, 55, 56, 59, 64, 65, 68, 71, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 23, 6, 86, 87, 83, 24], ⟨368, true, (134819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 45, 43, 14, 88, 84, 25], ⟨378, true, (145821/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 11, 8, 2, 29, 82, 81], ⟨456, true, (276053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 79, 45, 28, 30, 83, 82], ⟨457, true, (132353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 80, 85, 2, 36, 50, 94], ⟨17, true, (179713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [65, 81, 86, 3, 36, 35], ⟨79, true, (170289/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [66, 82, 87, 4, 26, 51, 71], ⟨247, false, (527941/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [67, 83, 88, 5, 36, 33, 45], ⟨127, true, (389/1600)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (389/1600)⟩, ⟨247, false, (527941/1000000)⟩, ⟨79, true, (170289/1000000)⟩, ⟨17, true, (179713/1000000)⟩, ⟨457, true, (132353/1000000)⟩, ⟨456, true, (276053/1000000)⟩, ⟨378, true, (145821/500000)⟩, ⟨368, true, (134819/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [68, 84, 89, 6, 36, 56], ⟨279, true, (45567/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [69, 85, 90, 7, 46, 30], ⟨179, true, (5963/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [69, 87, 88, 6, 44, 106, 105], ⟨27, true, (21013/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 88, 89, 7, 44, 105, 43], ⟨37, true, (82229/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [71, 89, 90, 8, 30, 65, 94], ⟨367, true, (132149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [71, 3, 57, 91, 56, 59, 43], ⟨78, true, (65529/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 4, 58, 92, 31, 49, 23], ⟨678, true, (235461/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [72, 91, 5, 55, 62, 95, 94], ⟨457, true, (67611/500000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (67611/500000)⟩, ⟨678, true, (235461/1000000)⟩, ⟨78, true, (65529/200000)⟩, ⟨367, true, (132149/1000000)⟩, ⟨37, true, (82229/200000)⟩, ⟨27, true, (21013/125000)⟩, ⟨179, true, (5963/62500)⟩, ⟨279, true, (45567/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [17, 92, 26, 1, 57, 59, 87], ⟨47, false, (198343/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [18, 93, 27, 2, 39, 36], ⟨579, true, (12021/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [19, 94, 28, 3, 33, 39], ⟨179, true, (49303/500000)⟩⟩, ⟨.polynomial 64, [26, 60, 105], ⟨24, true, (33341/100000)⟩⟩, ⟨.polynomial 66, [113, 61, 38], ⟨34, true, (203061/500000)⟩⟩, ⟨.polynomial 67, [114, 29, 103], ⟨13, true, (88969/250000)⟩⟩, ⟨.polynomial 0, [115, 111, 21], ⟨38, true, (320819/1000000)⟩⟩, ⟨.polynomial 1, [116, 39, 62], ⟨39, true, (484649/1000000)⟩⟩]
def state26 : List Endpoint := [⟨39, true, (484649/1000000)⟩, ⟨38, true, (320819/1000000)⟩, ⟨13, true, (88969/250000)⟩, ⟨34, true, (203061/500000)⟩, ⟨24, true, (33341/100000)⟩, ⟨179, true, (49303/500000)⟩, ⟨579, true, (12021/125000)⟩, ⟨47, false, (198343/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨39, true, (484649/1000000)⟩, ⟨38, true, (320819/1000000)⟩, ⟨13, true, (88969/250000)⟩, ⟨34, true, (203061/500000)⟩, ⟨24, true, (33341/100000)⟩, ⟨179, true, (49303/500000)⟩, ⟨579, true, (12021/125000)⟩, ⟨47, false, (198343/500000)⟩, ⟨457, true, (67611/500000)⟩, ⟨678, true, (235461/1000000)⟩, ⟨78, true, (65529/200000)⟩, ⟨367, true, (132149/1000000)⟩, ⟨37, true, (82229/200000)⟩, ⟨27, true, (21013/125000)⟩, ⟨279, true, (45567/250000)⟩, ⟨127, true, (389/1600)⟩, ⟨247, false, (527941/1000000)⟩, ⟨79, true, (170289/1000000)⟩, ⟨17, true, (179713/1000000)⟩, ⟨456, true, (276053/1000000)⟩, ⟨378, true, (145821/500000)⟩, ⟨368, true, (134819/1000000)⟩, ⟨268, true, (106901/1000000)⟩, ⟨689, false, (531579/1000000)⟩, ⟨678, false, (322807/1000000)⟩, ⟨168, false, (426319/1000000)⟩, ⟨469, false, (285161/500000)⟩, ⟨146, false, (251471/500000)⟩, ⟨679, true, (107337/1000000)⟩, ⟨467, true, (59389/250000)⟩, ⟨267, true, (107193/1000000)⟩, ⟨247, true, (1767/4000)⟩, ⟨478, true, (8191/62500)⟩, ⟨169, true, (9377/50000)⟩, ⟨468, true, (8191/62500)⟩, ⟨589, true, (36099/200000)⟩, ⟨234, true, (39593/250000)⟩, ⟨257, true, (38787/250000)⟩, ⟨369, true, (36191/250000)⟩, ⟨178, true, (139853/1000000)⟩, ⟨479, true, (13821/125000)⟩, ⟨278, false, (28073/50000)⟩, ⟨567, true, (70879/500000)⟩, ⟨268, false, (7731/40000)⟩, ⟨578, true, (6871/40000)⟩, ⟨356, true, (110681/500000)⟩, ⟨56, true, (26613/100000)⟩, ⟨378, false, (386797/1000000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨18, false, (1988/3125)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 41, 43, 44, 60, 63, 64, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [84, 18, 69], ⟨15, true, (365713/1000000)⟩⟩, ⟨.polynomial 102, [11, 18, 69], ⟨89, true, (295467/500000)⟩⟩, ⟨.polynomial 70, [82, 32, 13], ⟨237, true, (166171/500000)⟩⟩, ⟨.polynomial 2, [81, 80, 22], ⟨245, true, (462053/1000000)⟩⟩, ⟨.polynomial 103, [35, 18, 44], ⟨249, true, (367293/500000)⟩⟩, ⟨.polynomial 104, [42, 20, 74], ⟨125, true, (491273/1000000)⟩⟩, ⟨.polynomial 72, [36, 28, 15], ⟨278, true, (89911/200000)⟩⟩, ⟨.polynomial 4, [27, 80, 75], ⟨389, true, (238821/500000)⟩⟩]
def state27 : List Endpoint := [⟨389, true, (238821/500000)⟩, ⟨278, true, (89911/200000)⟩, ⟨125, true, (491273/1000000)⟩, ⟨249, true, (367293/500000)⟩, ⟨245, true, (462053/1000000)⟩, ⟨237, true, (166171/500000)⟩, ⟨89, true, (295467/500000)⟩, ⟨15, true, (365713/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [16, 78, 77], ⟨145, true, (160611/500000)⟩⟩, ⟨.polynomial 105, [51, 15, 37], ⟨569, true, (345263/1000000)⟩⟩, ⟨.polynomial 106, [49, 15, 78], ⟨189, true, (331459/1000000)⟩⟩, ⟨.polynomial 107, [20, 39, 79], ⟨689, true, (217899/500000)⟩⟩, ⟨.polynomial 6, [14, 95, 13, 11, 79], ⟨18, true, (382827/1000000)⟩⟩, ⟨.polynomial 8, [15, 94, 98, 0, 78], ⟨16, true, (173883/1000000)⟩⟩, ⟨.polynomial 108, [18, 44, 27, 92, 30], ⟨26, true, (24327/250000)⟩⟩, ⟨.polynomial 78, [93, 29, 10, 45, 31], ⟨269, true, (181257/1000000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (181257/1000000)⟩, ⟨26, true, (24327/250000)⟩, ⟨16, true, (173883/1000000)⟩, ⟨18, true, (382827/1000000)⟩, ⟨689, true, (217899/500000)⟩, ⟨189, true, (331459/1000000)⟩, ⟨569, true, (345263/1000000)⟩, ⟨145, true, (160611/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [19, 90, 101, 92, 82], ⟨346, true, (42259/250000)⟩⟩, ⟨.polynomial 80, [53, 89, 13, 92, 72], ⟨248, true, (29083/200000)⟩⟩, ⟨.polynomial 17, [94, 90, 93, 9, 73], ⟨148, true, (98011/500000)⟩⟩, ⟨.polynomial 81, [21, 10, 18, 95, 73], ⟨14, true, (379929/1000000)⟩⟩, ⟨.polynomial 82, [105, 8, 101, 58, 68], ⟨69, true, (258227/1000000)⟩⟩, ⟨.polynomial 109, [99, 9, 5, 55, 47], ⟨268, true, (22543/200000)⟩⟩, ⟨.polynomial 110, [52, 10, 0, 50, 46], ⟨269, true, (11387/62500)⟩⟩, ⟨.polynomial 111, [35, 91, 33, 96, 70], ⟨79, true, (177631/1000000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (177631/1000000)⟩, ⟨269, true, (11387/62500)⟩, ⟨268, true, (22543/200000)⟩, ⟨69, true, (258227/1000000)⟩, ⟨14, true, (379929/1000000)⟩, ⟨148, true, (98011/500000)⟩, ⟨248, true, (29083/200000)⟩, ⟨346, true, (42259/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 112, [21, 56, 55, 44, 65], ⟨347, true, (61407/200000)⟩⟩, ⟨.polynomial 83, [22, 93, 18, 98, 72], ⟨279, true, (46999/250000)⟩⟩, ⟨.polynomial 84, [57, 94, 0, 58, 67], ⟨479, true, (117053/1000000)⟩⟩, ⟨.polynomial 113, [69, 95, 71, 55, 51], ⟨579, true, (97957/1000000)⟩⟩, ⟨.polynomial 23, [29, 100, 111, 103, 81], ⟨48, true, (99401/500000)⟩⟩, ⟨.polynomial 85, [104, 64, 21, 101, 82], ⟨489, true, (77127/500000)⟩⟩, ⟨.polynomial 114, [63, 98, 19, 58, 53], ⟨179, true, (49869/500000)⟩⟩, ⟨.polynomial 29, [99, 117, 23, 115, 104, 114, 92], ⟨378, true, (5903/20000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (5903/20000)⟩, ⟨179, true, (49869/500000)⟩, ⟨489, true, (77127/500000)⟩, ⟨48, true, (99401/500000)⟩, ⟨579, true, (97957/1000000)⟩, ⟨479, true, (117053/1000000)⟩, ⟨279, true, (46999/250000)⟩, ⟨347, true, (61407/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 29, [79, 93, 24, 116, 105, 115, 118], ⟨789, false, (16999/100000)⟩⟩, ⟨.polynomial 87, [101, 79, 21, 117, 61, 116, 94], ⟨678, true, (240529/1000000)⟩⟩, ⟨.polynomial 115, [22, 30, 69, 112, 24, 16, 91], ⟨568, true, (314301/1000000)⟩⟩, ⟨.polynomial 116, [15, 65, 105, 20, 53, 113, 42], ⟨126, true, (16761/100000)⟩⟩, ⟨.polynomial 89, [70, 49, 117, 67, 7, 66, 77], ⟨46, true, (30073/200000)⟩⟩, ⟨.polynomial 117, [26, 122, 35, 111, 119, 58, 97], ⟨369, true, (154553/1000000)⟩⟩, ⟨.polynomial 118, [32, 1, 37, 116, 125, 57, 65], ⟨25, true, (132773/500000)⟩⟩, ⟨.polynomial 119, [0, 109, 38, 70, 126, 47, 46], ⟨125, true, (100243/200000)⟩⟩]
def state31 : List Endpoint := [⟨125, true, (100243/200000)⟩, ⟨25, true, (132773/500000)⟩, ⟨369, true, (154553/1000000)⟩, ⟨46, true, (30073/200000)⟩, ⟨126, true, (16761/100000)⟩, ⟨568, true, (314301/1000000)⟩, ⟨678, true, (240529/1000000)⟩, ⟨789, false, (16999/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨125, true, (100243/200000)⟩, ⟨369, true, (154553/1000000)⟩, ⟨46, true, (30073/200000)⟩, ⟨126, true, (16761/100000)⟩, ⟨568, true, (314301/1000000)⟩, ⟨678, true, (240529/1000000)⟩, ⟨789, false, (16999/100000)⟩, ⟨378, true, (5903/20000)⟩, ⟨179, true, (49869/500000)⟩, ⟨489, true, (77127/500000)⟩, ⟨48, true, (99401/500000)⟩, ⟨579, true, (97957/1000000)⟩, ⟨479, true, (117053/1000000)⟩, ⟨279, true, (46999/250000)⟩, ⟨347, true, (61407/200000)⟩, ⟨79, true, (177631/1000000)⟩, ⟨269, true, (11387/62500)⟩, ⟨268, true, (22543/200000)⟩, ⟨69, true, (258227/1000000)⟩, ⟨148, true, (98011/500000)⟩, ⟨248, true, (29083/200000)⟩, ⟨346, true, (42259/250000)⟩, ⟨26, true, (24327/250000)⟩, ⟨16, true, (173883/1000000)⟩, ⟨18, true, (382827/1000000)⟩, ⟨689, true, (217899/500000)⟩, ⟨145, true, (160611/500000)⟩, ⟨389, true, (238821/500000)⟩, ⟨245, true, (462053/1000000)⟩, ⟨89, true, (295467/500000)⟩, ⟨15, true, (365713/1000000)⟩, ⟨39, true, (484649/1000000)⟩, ⟨38, true, (320819/1000000)⟩, ⟨13, true, (88969/250000)⟩, ⟨47, false, (198343/500000)⟩, ⟨457, true, (67611/500000)⟩, ⟨78, true, (65529/200000)⟩, ⟨37, true, (82229/200000)⟩, ⟨247, false, (527941/1000000)⟩, ⟨17, true, (179713/1000000)⟩, ⟨456, true, (276053/1000000)⟩, ⟨368, true, (134819/1000000)⟩, ⟨168, false, (426319/1000000)⟩, ⟨469, false, (285161/500000)⟩, ⟨679, true, (107337/1000000)⟩, ⟨467, true, (59389/250000)⟩, ⟨267, true, (107193/1000000)⟩, ⟨247, true, (1767/4000)⟩, ⟨478, true, (8191/62500)⟩, ⟨169, true, (9377/50000)⟩, ⟨589, true, (36099/200000)⟩, ⟨278, false, (28073/50000)⟩, ⟨268, false, (7731/40000)⟩, ⟨578, true, (6871/40000)⟩, ⟨356, true, (110681/500000)⟩, ⟨368, false, (3267/15625)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨89, false, (775435453179/1000000000000)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨39, false, (351713211721/500000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (60321/100000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 31, 32, 36, 38, 39, 40, 41, 42, 47, 48, 50, 52, 56, 58, 59, 61, 65, 66, 68, 69, 70, 71, 72, 73, 75, 81, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 93, [33, 12, 88, 14, 31, 76, 34], ⟨139, true, (58123/200000)⟩⟩, ⟨.polynomial 120, [33, 50, 28, 24, 30, 81, 71], ⟨168, true, (281731/1000000)⟩⟩, ⟨.polynomial 121, [2, 89, 32, 19, 95, 6, 44], ⟨25, true, (274593/1000000)⟩⟩, ⟨.polynomial 122, [79, 28, 51, 52, 22, 47, 46], ⟨178, true, (151051/1000000)⟩⟩, ⟨.polynomial 123, [96, 78, 94, 31, 41, 54, 70], ⟨357, true, (225329/1000000)⟩⟩, ⟨.polynomial 41, [27, 7, 89], ⟨24, true, (340673/1000000)⟩⟩, ⟨.polynomial 42, [97, 8, 27], ⟨34, true, (412401/1000000)⟩⟩, ⟨.polynomial 45, [98, 25, 8], ⟨39, true, (25289/50000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (25289/50000)⟩, ⟨34, true, (412401/1000000)⟩, ⟨24, true, (340673/1000000)⟩, ⟨357, true, (225329/1000000)⟩, ⟨178, true, (151051/1000000)⟩, ⟨25, true, (274593/1000000)⟩, ⟨168, true, (281731/1000000)⟩, ⟨139, true, (58123/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 124, [79, 74, 35], ⟨39, false, (346441/500000)⟩⟩, ⟨.polynomial 47, [45, 24, 83], ⟨89, true, (149569/250000)⟩⟩, ⟨.polynomial 125, [57, 23, 22], ⟨249, true, (746799/1000000)⟩⟩, ⟨.polynomial 97, [57, 28, 16], ⟨278, true, (460437/1000000)⟩⟩, ⟨.polynomial 126, [0, 25, 86], ⟨289, true, (741433/1000000)⟩⟩, ⟨.polynomial 55, [8, 92, 24], ⟨359, true, (208143/500000)⟩⟩, ⟨.polynomial 127, [94, 69, 56], ⟨138, false, (542407/1000000)⟩⟩, ⟨.polynomial 56, [22, 94, 89], ⟨389, true, (9623/20000)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (9623/20000)⟩, ⟨138, false, (542407/1000000)⟩, ⟨359, true, (208143/500000)⟩, ⟨289, true, (741433/1000000)⟩, ⟨278, true, (460437/1000000)⟩, ⟨249, true, (746799/1000000)⟩, ⟨89, true, (149569/250000)⟩, ⟨39, false, (346441/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 58, [92, 73, 24], ⟨479, false, (216077/1000000)⟩⟩, ⟨.polynomial 98, [62, 29, 61], ⟨469, true, (230973/500000)⟩⟩, ⟨.polynomial 59, [14, 26, 92], ⟨189, true, (343789/1000000)⟩⟩, ⟨.polynomial 61, [5, 78], ⟨589, true, (183199/1000000)⟩⟩, ⟨.polynomial 128, [50], ⟨13, true, (365713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [93, 101, 44, 112, 14, 103], ⟨346, true, (42547/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [94, 102, 45, 113, 32, 103, 41], ⟨468, true, (32829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [94, 64, 110, 114, 2, 47], ⟨16, true, (176199/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (176199/1000000)⟩, ⟨468, true, (32829/250000)⟩, ⟨346, true, (42547/250000)⟩, ⟨13, true, (365713/1000000)⟩, ⟨589, true, (183199/1000000)⟩, ⟨189, true, (343789/1000000)⟩, ⟨469, true, (230973/500000)⟩, ⟨479, false, (216077/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨16, true, (176199/1000000)⟩, ⟨468, true, (32829/250000)⟩, ⟨346, true, (42547/250000)⟩, ⟨13, true, (365713/1000000)⟩, ⟨589, true, (183199/1000000)⟩, ⟨189, true, (343789/1000000)⟩, ⟨469, true, (230973/500000)⟩, ⟨479, false, (216077/1000000)⟩, ⟨389, true, (9623/20000)⟩, ⟨138, false, (542407/1000000)⟩, ⟨289, true, (741433/1000000)⟩, ⟨278, true, (460437/1000000)⟩, ⟨249, true, (746799/1000000)⟩, ⟨89, true, (149569/250000)⟩, ⟨39, false, (346441/500000)⟩, ⟨39, true, (25289/50000)⟩, ⟨24, true, (340673/1000000)⟩, ⟨357, true, (225329/1000000)⟩, ⟨178, true, (151051/1000000)⟩, ⟨25, true, (274593/1000000)⟩, ⟨168, true, (281731/1000000)⟩, ⟨139, true, (58123/200000)⟩, ⟨369, true, (154553/1000000)⟩, ⟨46, true, (30073/200000)⟩, ⟨126, true, (16761/100000)⟩, ⟨789, false, (16999/100000)⟩, ⟨378, true, (5903/20000)⟩, ⟨179, true, (49869/500000)⟩, ⟨489, true, (77127/500000)⟩, ⟨48, true, (99401/500000)⟩, ⟨579, true, (97957/1000000)⟩, ⟨479, true, (117053/1000000)⟩, ⟨279, true, (46999/250000)⟩, ⟨79, true, (177631/1000000)⟩, ⟨269, true, (11387/62500)⟩, ⟨148, true, (98011/500000)⟩, ⟨248, true, (29083/200000)⟩, ⟨26, true, (24327/250000)⟩, ⟨18, true, (382827/1000000)⟩, ⟨145, true, (160611/500000)⟩, ⟨245, true, (462053/1000000)⟩, ⟨38, true, (320819/1000000)⟩, ⟨457, true, (67611/500000)⟩, ⟨247, false, (527941/1000000)⟩, ⟨17, true, (179713/1000000)⟩, ⟨456, true, (276053/1000000)⟩, ⟨368, true, (134819/1000000)⟩, ⟨278, false, (28073/50000)⟩, ⟨268, false, (7731/40000)⟩, ⟨578, true, (6871/40000)⟩, ⟨356, true, (110681/500000)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨145, false, (9697594593/20000000000)⟩, ⟨389, false, (3150380832003/5500000000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 44, 46, 48, 50, 52, 56, 59, 62, 63, 64, 65, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [64, 46, 80, 84, 15, 13], ⟨69, true, (64971/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [65, 47, 81, 85, 15, 9], ⟨369, false, (63357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [66, 48, 82, 86, 85, 19, 51], ⟨567, true, (142691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 49, 83, 87, 84, 24, 8], ⟨169, true, (3971/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [18, 26, 3, 88, 45, 12], ⟨368, true, (68071/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 73, 49, 88, 34, 76, 40], ⟨478, true, (32829/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 36, 39, 89, 22, 46, 18], ⟨247, true, (91551/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 37, 40, 90, 44, 83, 41], ⟨267, true, (110201/1000000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (110201/1000000)⟩, ⟨247, true, (91551/200000)⟩, ⟨478, true, (32829/250000)⟩, ⟨368, true, (68071/500000)⟩, ⟨169, true, (3971/20000)⟩, ⟨567, true, (142691/1000000)⟩, ⟨369, false, (63357/250000)⟩, ⟨69, true, (64971/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 38, 41, 91, 31, 53, 14], ⟨467, true, (50321/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 82, 33, 88, 20, 35, 27], ⟨678, true, (245959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 83, 34, 89, 42, 82, 37], ⟨679, true, (54983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 84, 35, 90, 21, 19, 16], ⟨689, true, (451391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [55, 3, 4, 89, 24, 44], ⟨269, true, (189001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [56, 4, 5, 90, 72, 20], ⟨469, false, (563249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [57, 5, 6, 91, 72, 42, 39], ⟨689, false, (522931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 21, 2, 92, 51, 25], ⟨268, true, (28237/250000)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (28237/250000)⟩, ⟨689, false, (522931/1000000)⟩, ⟨469, false, (563249/1000000)⟩, ⟨269, true, (189001/1000000)⟩, ⟨689, true, (451391/1000000)⟩, ⟨679, true, (54983/500000)⟩, ⟨678, true, (245959/1000000)⟩, ⟨467, true, (50321/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 47, 48, 9, 94, 90, 24], ⟨378, true, (301099/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [64, 7, 1, 9, 60, 53], ⟨246, false, (164503/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 6, 5, 2, 58, 89, 88], ⟨456, true, (28811/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [73, 86, 91, 2, 22, 57, 100], ⟨17, true, (92167/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [74, 87, 92, 3, 35, 33], ⟨79, true, (35851/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [75, 88, 93, 4, 42, 26], ⟨179, true, (51501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [75, 90, 91, 64, 38, 41, 107], ⟨27, true, (175333/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [76, 91, 92, 65, 25, 73, 96], ⟨367, true, (16553/125000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (16553/125000)⟩, ⟨27, true, (175333/1000000)⟩, ⟨179, true, (51501/500000)⟩, ⟨79, true, (35851/200000)⟩, ⟨17, true, (92167/500000)⟩, ⟨456, true, (28811/100000)⟩, ⟨246, false, (164503/1000000)⟩, ⟨378, true, (301099/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨367, true, (16553/125000)⟩, ⟨27, true, (175333/1000000)⟩, ⟨179, true, (51501/500000)⟩, ⟨79, true, (35851/200000)⟩, ⟨17, true, (92167/500000)⟩, ⟨456, true, (28811/100000)⟩, ⟨246, false, (164503/1000000)⟩, ⟨378, true, (301099/1000000)⟩, ⟨689, false, (522931/1000000)⟩, ⟨469, false, (563249/1000000)⟩, ⟨689, true, (451391/1000000)⟩, ⟨679, true, (54983/500000)⟩, ⟨467, true, (50321/200000)⟩, ⟨267, true, (110201/1000000)⟩, ⟨247, true, (91551/200000)⟩, ⟨478, true, (32829/250000)⟩, ⟨368, true, (68071/500000)⟩, ⟨169, true, (3971/20000)⟩, ⟨567, true, (142691/1000000)⟩, ⟨369, false, (63357/250000)⟩, ⟨69, true, (64971/250000)⟩, ⟨16, true, (176199/1000000)⟩, ⟨468, true, (32829/250000)⟩, ⟨346, true, (42547/250000)⟩, ⟨13, true, (365713/1000000)⟩, ⟨589, true, (183199/1000000)⟩, ⟨189, true, (343789/1000000)⟩, ⟨138, false, (542407/1000000)⟩, ⟨89, true, (149569/250000)⟩, ⟨39, false, (346441/500000)⟩, ⟨178, true, (151051/1000000)⟩, ⟨168, true, (281731/1000000)⟩, ⟨369, true, (154553/1000000)⟩, ⟨46, true, (30073/200000)⟩, ⟨489, true, (77127/500000)⟩, ⟨48, true, (99401/500000)⟩, ⟨479, true, (117053/1000000)⟩, ⟨248, true, (29083/200000)⟩, ⟨18, true, (382827/1000000)⟩, ⟨145, true, (160611/500000)⟩, ⟨268, false, (7731/40000)⟩, ⟨189, false, (15507363291/31250000000)⟩, ⟨149, false, (2555088237/6250000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨135, false, (79673/100000)⟩, ⟨345, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨49, false, (741321080517/1000000000000)⟩, ⟨38, false, (21729833459/55000000000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨35, false, (79673/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10302405407/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 37, 38, 42, 44, 46, 47, 52, 53, 55, 60, 62, 63, 72, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 2, 36, 57, 33, 21, 20], ⟨67, true, (45669/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 3, 37, 58, 36, 39, 29], ⟨78, true, (342367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 4, 38, 59, 24, 33, 12], ⟨678, true, (61799/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [12, 14, 39, 15, 37, 11], ⟨789, false, (78563/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [45, 59, 6, 34, 43, 63, 62], ⟨457, true, (135771/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [13, 60, 16, 2, 38, 40, 56], ⟨47, false, (96261/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [14, 61, 17, 3, 12, 43, 53], ⟨247, false, (521097/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [15, 62, 18, 4, 47, 53], ⟨278, false, (556793/1000000)⟩⟩]
def state38 : List Endpoint := [⟨278, false, (556793/1000000)⟩, ⟨247, false, (521097/1000000)⟩, ⟨47, false, (96261/250000)⟩, ⟨457, true, (135771/1000000)⟩, ⟨789, false, (78563/500000)⟩, ⟨678, true, (61799/250000)⟩, ⟨78, true, (342367/1000000)⟩, ⟨67, true, (45669/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 4,6, false⟩, [16, 63, 19, 5, 30, 17], ⟨467, false, (317021/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 64, 20, 6, 26, 35], ⟨179, true, (21521/200000)⟩⟩, ⟨.polynomial 66, [82, 43, 33], ⟨34, true, (413553/1000000)⟩⟩, ⟨.polynomial 0, [83, 79, 27], ⟨38, true, (161071/500000)⟩⟩, ⟨.polynomial 69, [83, 16, 68], ⟨15, true, (185167/500000)⟩⟩, ⟨.polynomial 102, [11, 16, 68], ⟨89, true, (307311/500000)⟩⟩, ⟨.polynomial 70, [81, 27, 14], ⟨237, true, (537/1600)⟩⟩, ⟨.polynomial 2, [80, 79, 20], ⟨245, true, (47411/100000)⟩⟩]
def state39 : List Endpoint := [⟨245, true, (47411/100000)⟩, ⟨237, true, (537/1600)⟩, ⟨89, true, (307311/500000)⟩, ⟨15, true, (185167/500000)⟩, ⟨38, true, (161071/500000)⟩, ⟨34, true, (413553/1000000)⟩, ⟨179, true, (21521/200000)⟩, ⟨467, false, (317021/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 4, [23, 76, 71], ⟨389, true, (487099/1000000)⟩⟩, ⟨.polynomial 74, [12, 74, 73], ⟨145, true, (321771/1000000)⟩⟩, ⟨.polynomial 129, [30, 54, 29], ⟨469, true, (14957/31250)⟩⟩, ⟨.polynomial 106, [49, 9, 74], ⟨189, true, (43957/125000)⟩⟩, ⟨.polynomial 6, [44, 90, 8, 7, 74], ⟨18, true, (195907/500000)⟩⟩, ⟨.polynomial 8, [45, 89, 93, 0, 73], ⟨16, true, (89157/500000)⟩⟩, ⟨.polynomial 130, [7, 59, 88, 36, 14], ⟨234, true, (164111/1000000)⟩⟩, ⟨.polynomial 13, [12, 84, 95, 86, 76], ⟨346, true, (170399/1000000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (170399/1000000)⟩, ⟨234, true, (164111/1000000)⟩, ⟨16, true, (89157/500000)⟩, ⟨18, true, (195907/500000)⟩, ⟨189, true, (43957/125000)⟩, ⟨469, true, (14957/31250)⟩, ⟨145, true, (321771/1000000)⟩, ⟨389, true, (487099/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 131, [96, 7, 12, 56, 53], ⟨368, true, (27447/200000)⟩⟩, ⟨.polynomial 80, [2, 84, 9, 87, 70], ⟨248, true, (74793/500000)⟩⟩, ⟨.polynomial 17, [89, 85, 88, 8, 71], ⟨148, true, (196151/1000000)⟩⟩, ⟨.polynomial 81, [51, 9, 14, 90, 71], ⟨14, true, (77427/200000)⟩⟩, ⟨.polynomial 132, [61, 41, 27, 93, 19], ⟨26, true, (52929/500000)⟩⟩, ⟨.polynomial 133, [94, 29, 42, 5, 20], ⟨236, true, (613/6250)⟩⟩, ⟨.polynomial 134, [95, 41, 43, 11, 21], ⟨269, true, (39727/200000)⟩⟩, ⟨.polynomial 109, [96, 41, 0, 53, 40], ⟨268, true, (3021/25000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (3021/25000)⟩, ⟨269, true, (39727/200000)⟩, ⟨236, true, (613/6250)⟩, ⟨26, true, (52929/500000)⟩, ⟨14, true, (77427/200000)⟩, ⟨148, true, (196151/1000000)⟩, ⟨248, true, (74793/500000)⟩, ⟨368, true, (27447/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨268, true, (3021/25000)⟩, ⟨269, true, (39727/200000)⟩, ⟨236, true, (613/6250)⟩, ⟨26, true, (52929/500000)⟩, ⟨14, true, (77427/200000)⟩, ⟨148, true, (196151/1000000)⟩, ⟨248, true, (74793/500000)⟩, ⟨368, true, (27447/200000)⟩, ⟨16, true, (89157/500000)⟩, ⟨189, true, (43957/125000)⟩, ⟨469, true, (14957/31250)⟩, ⟨389, true, (487099/1000000)⟩, ⟨245, true, (47411/100000)⟩, ⟨89, true, (307311/500000)⟩, ⟨38, true, (161071/500000)⟩, ⟨467, false, (317021/1000000)⟩, ⟨278, false, (556793/1000000)⟩, ⟨247, false, (521097/1000000)⟩, ⟨47, false, (96261/250000)⟩, ⟨457, true, (135771/1000000)⟩, ⟨789, false, (78563/500000)⟩, ⟨27, true, (175333/1000000)⟩, ⟨17, true, (92167/500000)⟩, ⟨456, true, (28811/100000)⟩, ⟨378, true, (301099/1000000)⟩, ⟨689, false, (522931/1000000)⟩, ⟨469, false, (563249/1000000)⟩, ⟨689, true, (451391/1000000)⟩, ⟨679, true, (54983/500000)⟩, ⟨467, true, (50321/200000)⟩, ⟨267, true, (110201/1000000)⟩, ⟨247, true, (91551/200000)⟩, ⟨478, true, (32829/250000)⟩, ⟨169, true, (3971/20000)⟩, ⟨567, true, (142691/1000000)⟩, ⟨369, false, (63357/250000)⟩, ⟨468, true, (32829/250000)⟩, ⟨13, true, (365713/1000000)⟩, ⟨589, true, (183199/1000000)⟩, ⟨138, false, (542407/1000000)⟩, ⟨479, true, (117053/1000000)⟩, ⟨358, false, (39679/100000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (2900603575833/5500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 15, 16, 18, 20, 23, 24, 25, 26, 27, 28, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 54, 56, 57, 59, 68, 75, 78, 79, 80, 81, 82, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 100, 101, 102, 103, 104] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 135, [21, 19, 61, 31, 18], ⟨257, true, (86193/500000)⟩⟩, ⟨.polynomial 136, [32, 29, 31, 41, 16], ⟨279, true, (12467/62500)⟩⟩, ⟨.polynomial 84, [33, 50, 0, 34, 18], ⟨479, true, (61751/500000)⟩⟩, ⟨.polynomial 137, [22, 31, 0, 37, 18], ⟨579, true, (102683/1000000)⟩⟩, ⟨.polynomial 23, [18, 56, 64, 59, 45], ⟨48, true, (24889/125000)⟩⟩, ⟨.polynomial 85, [60, 43, 16, 57, 46], ⟨489, true, (31421/200000)⟩⟩, ⟨.polynomial 114, [39, 54, 15, 34, 31], ⟨179, true, (109259/1000000)⟩⟩, ⟨.polynomial 138, [35, 19, 4, 63, 17, 6, 22], ⟨259, true, (230473/500000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (230473/500000)⟩, ⟨179, true, (109259/1000000)⟩, ⟨489, true, (31421/200000)⟩, ⟨48, true, (24889/125000)⟩, ⟨579, true, (102683/1000000)⟩, ⟨479, true, (61751/500000)⟩, ⟨279, true, (12467/62500)⟩, ⟨257, true, (86193/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 116, [12, 38, 58, 11, 30, 65, 26], ⟨126, true, (180889/1000000)⟩⟩, ⟨.polynomial 89, [45, 30, 67, 40, 4, 39, 25], ⟨46, true, (157217/1000000)⟩⟩, ⟨.polynomial 117, [19, 72, 23, 64, 69, 17, 45], ⟨18, true, (202477/500000)⟩⟩, ⟨.polynomial 139, [23, 38, 62, 11, 3, 47, 54], ⟨568, true, (334707/1000000)⟩⟩, ⟨.polynomial 122, [62, 39, 44, 45, 17, 40, 38], ⟨178, true, (39779/250000)⟩⟩, ⟨.polynomial 40, [50, 61, 2, 66, 27, 6, 52], ⟨79, true, (197027/1000000)⟩⟩, ⟨.polynomial 41, [17, 4, 71], ⟨24, true, (14243/40000)⟩⟩, ⟨.polynomial 140, [18, 73, 15], ⟨28, true, (159849/500000)⟩⟩]
def state43 : List Endpoint := [⟨28, true, (159849/500000)⟩, ⟨24, true, (14243/40000)⟩, ⟨79, true, (197027/1000000)⟩, ⟨178, true, (39779/250000)⟩, ⟨568, true, (334707/1000000)⟩, ⟨18, true, (202477/500000)⟩, ⟨46, true, (157217/1000000)⟩, ⟨126, true, (180889/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨28, true, (159849/500000)⟩, ⟨24, true, (14243/40000)⟩, ⟨79, true, (197027/1000000)⟩, ⟨178, true, (39779/250000)⟩, ⟨568, true, (334707/1000000)⟩, ⟨46, true, (157217/1000000)⟩, ⟨126, true, (180889/1000000)⟩, ⟨179, true, (109259/1000000)⟩, ⟨489, true, (31421/200000)⟩, ⟨48, true, (24889/125000)⟩, ⟨579, true, (102683/1000000)⟩, ⟨479, true, (61751/500000)⟩, ⟨279, true, (12467/62500)⟩, ⟨268, true, (3021/25000)⟩, ⟨269, true, (39727/200000)⟩, ⟨236, true, (613/6250)⟩, ⟨26, true, (52929/500000)⟩, ⟨148, true, (196151/1000000)⟩, ⟨248, true, (74793/500000)⟩, ⟨16, true, (89157/500000)⟩, ⟨389, true, (487099/1000000)⟩, ⟨245, true, (47411/100000)⟩, ⟨247, false, (521097/1000000)⟩, ⟨789, false, (78563/500000)⟩, ⟨17, true, (92167/500000)⟩, ⟨456, true, (28811/100000)⟩, ⟨378, true, (301099/1000000)⟩, ⟨689, true, (451391/1000000)⟩, ⟨679, true, (54983/500000)⟩, ⟨467, true, (50321/200000)⟩, ⟨247, true, (91551/200000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨123, false, (557645696823/1000000000000)⟩, ⟨59, false, (506743465737/1000000000000)⟩, ⟨15, false, (39597481/78125000)⟩, ⟨13, false, (39597481/78125000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 27, 28, 33, 36, 38, 39, 40, 43, 44, 45, 47, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 72, 73, 77, 78] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 125, [30, 12, 11], ⟨249, true, (780729/1000000)⟩⟩, ⟨.polynomial 52, [43, 14, 5], ⟨258, true, (548547/1000000)⟩⟩, ⟨.polynomial 141, [15, 16, 29], ⟨289, true, (385433/500000)⟩⟩, ⟨.polynomial 98, [32, 14, 31], ⟨469, true, (485073/1000000)⟩⟩, ⟨.polynomial 59, [7, 11, 41], ⟨189, true, (2891/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [41, 46, 24, 50, 7, 45, 12], ⟨679, true, (11507/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [41, 44, 30, 50, 15, 45, 23], ⟨478, true, (131397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [41, 17, 9, 51, 8, 28, 6], ⟨247, true, (239951/500000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (239951/500000)⟩, ⟨478, true, (131397/1000000)⟩, ⟨679, true, (11507/100000)⟩, ⟨189, true, (2891/8000)⟩, ⟨469, true, (485073/1000000)⟩, ⟨289, true, (385433/500000)⟩, ⟨258, true, (548547/1000000)⟩, ⟨249, true, (780729/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [42, 18, 10, 52, 24, 50, 22], ⟨267, true, (7187/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [43, 19, 11, 53, 9, 7, 6], ⟨278, true, (491477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [44, 20, 12, 54, 15, 35, 6], ⟨467, true, (268279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [44, 52, 17, 26, 1, 37, 14], ⟨678, true, (260601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [45, 53, 18, 27, 9, 32, 7], ⟨689, true, (470449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,4, true⟩, [35, 2, 4, 56, 35], ⟨246, false, (68913/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [36, 3, 5, 57, 13, 26], ⟨269, true, (41577/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [37, 4, 6, 58, 46, 23, 38], ⟨689, false, (506393/1000000)⟩⟩]
def state45 : List Endpoint := [⟨689, false, (506393/1000000)⟩, ⟨269, true, (41577/200000)⟩, ⟨246, false, (68913/500000)⟩, ⟨689, true, (470449/1000000)⟩, ⟨678, true, (260601/1000000)⟩, ⟨467, true, (268279/1000000)⟩, ⟨278, true, (491477/1000000)⟩, ⟨267, true, (7187/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨689, false, (506393/1000000)⟩, ⟨269, true, (41577/200000)⟩, ⟨246, false, (68913/500000)⟩, ⟨689, true, (470449/1000000)⟩, ⟨678, true, (260601/1000000)⟩, ⟨267, true, (7187/62500)⟩, ⟨247, true, (239951/500000)⟩, ⟨478, true, (131397/1000000)⟩, ⟨679, true, (11507/100000)⟩, ⟨469, true, (485073/1000000)⟩, ⟨489, true, (31421/200000)⟩, ⟨268, true, (3021/25000)⟩, ⟨248, true, (74793/500000)⟩, ⟨289, false, (853811/1000000)⟩, ⟨249, false, (853811/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 24, 29, 34, 47, 48, 53, 59] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [13, 3, 1, 11, 13], ⟨268, false, (175477/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [1, 16, 9, 5, 3, 13, 15], ⟨247, false, (494313/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [2, 17, 10, 6, 1, 15], ⟨278, false, (535219/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,9, false⟩, [3, 18, 11, 7, 12, 13], ⟨479, true, (7799/62500)⟩⟩, ⟨.polynomial 142, [2, 20, 9], ⟨467, false, (286321/1000000)⟩⟩, ⟨.polynomial 103, [19, 11, 1], ⟨279, false, (1993/8000)⟩⟩, ⟨.polynomial 136, [12, 14, 11, 2, 1], ⟨279, true, (30373/125000)⟩⟩, ⟨.polynomial 136, [1, 2, 13, 15, 12], ⟨479, false, (5603/40000)⟩⟩]
def state46 : List Endpoint := [⟨479, false, (5603/40000)⟩, ⟨279, true, (30373/125000)⟩, ⟨279, false, (1993/8000)⟩, ⟨467, false, (286321/1000000)⟩, ⟨479, true, (7799/62500)⟩, ⟨278, false, (535219/1000000)⟩, ⟨247, false, (494313/1000000)⟩, ⟨268, false, (175477/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 84, [14, 23, 1, 15, 0], ⟨278, true, (546551/1000000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (546551/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  exact false_of_endpoints (index := areaIndex (2,7,8))
    (l := 0) (u := 6) (low := (546551/1000000)) (high := (535219/1000000))
    hstate47 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(2118143/5500000),true⟩)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmppmppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmpl
