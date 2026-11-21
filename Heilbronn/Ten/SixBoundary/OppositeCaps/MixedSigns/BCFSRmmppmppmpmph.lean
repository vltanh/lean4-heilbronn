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

/-! The scalar contradiction of the BC/FS route Rmmppmppmpmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmph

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

def splitBox : Box := [((32179/250000),(90257/200000)), ((25047/200000),(239453/500000)), ((266921/500000),(105957/125000)), ((425257/1000000),(100639/125000)), ((266917/500000),(105957/125000)), ((68589/125000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((416731/500000),1), ((2118143/5500000),(31657/55000)), ((25047/200000),(59901/125000)), ((809619/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-51591964851/2750000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1300704159219/11000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-118342906727/1375000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((6499807923/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((8009962289/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-39332198021/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨135, false, (105957/125000)⟩, ⟨349, false, (99391549873/125000000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨14, false, (742551/1000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (4103065929/31250000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11548654553/62500000000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (43679771811/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44457057221/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (364157802473/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((364157802473/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (405597747761/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((405597747761/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (474113653529/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((474113653529/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (13898384287/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((13898384287/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (722421/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((722421/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (3204867907/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((3204867907/6875000000))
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
    cap_seed hs (2,1,8) false (166847373251/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((166847373251/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (3945736388343/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((3945736388343/5500000000000))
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
    cap_seed hs (0,8,9) true (16783472643/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((16783472643/20000000000))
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
    cap_seed hs (0,4,1) true (742551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((742551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (153077634521/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((153077634521/275000000000))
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (43679771811/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-43679771811/125000000000))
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
    floor_seed hs (0,5,8) false (477666218193/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-477666218193/1375000000000))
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
    floor_seed hs (0,2,5) true (44457057221/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44457057221/250000000000))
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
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
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (1,[357, 89]), (-1,[57, 389]), (-1,[37, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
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
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 54, 40], ⟨245, true, (158649/500000)⟩⟩, ⟨.polynomial 1, [49, 44, 33], ⟨349, true, (185389/500000)⟩⟩, ⟨.polynomial 2, [75, 52, 73, 54, 13], ⟨29, true, (108469/1000000)⟩⟩, ⟨.polynomial 3, [63, 59, 62, 60, 13], ⟨234, true, (103443/1000000)⟩⟩, ⟨.polynomial 4, [62, 57, 60, 58, 18], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [75, 50, 73, 51, 28], ⟨356, true, (19719/125000)⟩⟩, ⟨.polynomial 6, [2, 37, 62, 53, 14], ⟨248, true, (9327/100000)⟩⟩, ⟨.polynomial 7, [0, 44, 63, 45, 21], ⟨489, true, (10611/100000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (10611/100000)⟩, ⟨248, true, (9327/100000)⟩, ⟨356, true, (19719/125000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103443/1000000)⟩, ⟨29, true, (108469/1000000)⟩, ⟨349, true, (185389/500000)⟩, ⟨245, true, (158649/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 46, 55, 49, 10], ⟨345, true, (9751/62500)⟩⟩, ⟨.polynomial 8, [58, 47, 56, 50, 18], ⟨148, true, (144251/1000000)⟩⟩, ⟨.polynomial 9, [80, 40, 75, 56, 29], ⟨357, true, (19719/125000)⟩⟩, ⟨.polynomial 10, [80, 46, 74, 60, 32], ⟨139, true, (32089/200000)⟩⟩, ⟨.polynomial 11, [79, 50, 76, 59, 18], ⟨48, true, (62483/500000)⟩⟩, ⟨.polynomial 12, [73, 5, 63, 60, 17], ⟨248, true, (337/3125)⟩⟩, ⟨.polynomial 13, [11, 49, 77, 70, 34], ⟨129, true, (56827/500000)⟩⟩, ⟨.polynomial 14, [74, 41, 65, 58, 19], ⟨279, true, (131143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (131143/1000000)⟩, ⟨129, true, (56827/500000)⟩, ⟨248, true, (337/3125)⟩, ⟨48, true, (62483/500000)⟩, ⟨139, true, (32089/200000)⟩, ⟨357, true, (19719/125000)⟩, ⟨148, true, (144251/1000000)⟩, ⟨345, true, (9751/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [43, 92, 66, 85, 1, 83, 27], ⟨39, true, (75303/250000)⟩⟩, ⟨.polynomial 16, [43, 87, 59, 82, 60, 81, 35], ⟨378, true, (85713/500000)⟩⟩, ⟨.polynomial 17, [87, 72, 63, 92, 86, 73, 34], ⟨16, true, (103793/1000000)⟩⟩, ⟨.polynomial 18, [65, 91, 85, 80, 88, 73, 43], ⟨126, true, (119789/1000000)⟩⟩, ⟨.polynomial 19, [54, 17, 82, 76, 7, 15, 30], ⟨46, true, (6503/62500)⟩⟩, ⟨.polynomial 20, [57, 71, 54, 6, 11, 5, 34], ⟨178, true, (10749/100000)⟩⟩, ⟨.polynomial 21, [21, 67, 76, 71, 80, 68, 37], ⟨456, true, (191371/1000000)⟩⟩, ⟨.polynomial 22, [50, 84, 73, 68, 8, 67, 34], ⟨369, true, (121139/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (121139/1000000)⟩, ⟨456, true, (191371/1000000)⟩, ⟨178, true, (10749/100000)⟩, ⟨46, true, (6503/62500)⟩, ⟨126, true, (119789/1000000)⟩, ⟨16, true, (103793/1000000)⟩, ⟨378, true, (85713/500000)⟩, ⟨39, true, (75303/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [90, 67, 54, 7, 89, 12, 29], ⟨17, true, (95347/1000000)⟩⟩, ⟨.polynomial 24, [100, 54, 81, 90, 22, 64, 45], ⟨257, true, (60287/500000)⟩⟩, ⟨.polynomial 25, [12, 55, 18, 0, 76, 65, 39], ⟨578, true, (3121/31250)⟩⟩, ⟨.polynomial 26, [97, 55, 93, 70, 96, 56, 34], ⟨79, true, (11979/100000)⟩⟩, ⟨.polynomial 27, [100, 7, 86], ⟨24, true, (4532/15625)⟩⟩, ⟨.polynomial 28, [97, 10, 74], ⟨13, true, (289793/1000000)⟩⟩, ⟨.polynomial 29, [95, 5, 60], ⟨15, true, (281347/1000000)⟩⟩, ⟨.polynomial 30, [92, 26, 7], ⟨239, true, (172641/500000)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (172641/500000)⟩, ⟨15, true, (281347/1000000)⟩, ⟨13, true, (289793/1000000)⟩, ⟨24, true, (4532/15625)⟩, ⟨79, true, (11979/100000)⟩, ⟨578, true, (3121/31250)⟩, ⟨257, true, (60287/500000)⟩, ⟨17, true, (95347/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [90, 86, 9], ⟨245, true, (377371/1000000)⟩⟩, ⟨.polynomial 32, [7, 17, 62], ⟨259, true, (344717/1000000)⟩⟩, ⟨.polynomial 33, [23, 77, 63], ⟨359, true, (42969/125000)⟩⟩, ⟨.polynomial 34, [17, 78, 61], ⟨389, true, (178713/500000)⟩⟩, ⟨.polynomial 35, [14, 64, 62], ⟨189, true, (29349/100000)⟩⟩, ⟨.polynomial 36, [2, 41], ⟨589, true, (22379/200000)⟩⟩, ⟨.polynomial 37, [29], ⟨135, false, (52749/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 97, 18, 111, 106, 99, 86], ⟨368, true, (60433/500000)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (60433/500000)⟩, ⟨135, false, (52749/62500)⟩, ⟨589, true, (22379/200000)⟩, ⟨189, true, (29349/100000)⟩, ⟨389, true, (178713/500000)⟩, ⟨359, true, (42969/125000)⟩, ⟨259, true, (344717/1000000)⟩, ⟨245, true, (377371/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨368, true, (60433/500000)⟩, ⟨135, false, (52749/62500)⟩, ⟨589, true, (22379/200000)⟩, ⟨189, true, (29349/100000)⟩, ⟨389, true, (178713/500000)⟩, ⟨259, true, (344717/1000000)⟩, ⟨245, true, (377371/1000000)⟩, ⟨239, true, (172641/500000)⟩, ⟨15, true, (281347/1000000)⟩, ⟨13, true, (289793/1000000)⟩, ⟨24, true, (4532/15625)⟩, ⟨79, true, (11979/100000)⟩, ⟨578, true, (3121/31250)⟩, ⟨257, true, (60287/500000)⟩, ⟨17, true, (95347/1000000)⟩, ⟨369, true, (121139/1000000)⟩, ⟨178, true, (10749/100000)⟩, ⟨126, true, (119789/1000000)⟩, ⟨16, true, (103793/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56827/500000)⟩, ⟨248, true, (337/3125)⟩, ⟨48, true, (62483/500000)⟩, ⟨357, true, (19719/125000)⟩, ⟨148, true, (144251/1000000)⟩, ⟨345, true, (9751/62500)⟩, ⟨489, true, (10611/100000)⟩, ⟨356, true, (19719/125000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨349, true, (185389/500000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 75, 76, 77, 78, 81, 83, 85, 86, 87, 89, 90, 91, 94, 96, 98, 100, 101, 102, 103, 104, 105, 108, 110, 111, 112, 113, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 64, 18, 79, 22, 66, 24], ⟨468, true, (21059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [50, 1, 76, 80, 79, 24, 13], ⟨567, true, (52483/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [49, 58, 16, 80, 24, 63, 26], ⟨478, true, (21059/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [49, 58, 14, 81, 13, 9, 74], ⟨247, true, (366351/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 59, 15, 82, 86, 74, 32], ⟨267, true, (19727/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [49, 32, 75, 79, 88, 14, 13], ⟨16, true, (7129/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [49, 70, 23, 80, 12, 31, 68], ⟨456, true, (206893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 71, 24, 81, 78, 36, 65], ⟨469, true, (71557/200000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (71557/200000)⟩, ⟨456, true, (206893/1000000)⟩, ⟨16, true, (7129/50000)⟩, ⟨267, true, (19727/200000)⟩, ⟨247, true, (366351/1000000)⟩, ⟨478, true, (21059/200000)⟩, ⟨567, true, (52483/500000)⟩, ⟨468, true, (21059/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 72, 25, 82, 27, 71, 62], ⟨679, true, (19727/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [52, 73, 26, 83, 77, 13, 12], ⟨689, true, (72967/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [52, 3, 80, 82, 81, 15], ⟨269, true, (7/50)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [53, 4, 81, 83, 49, 37, 13], ⟨689, false, (76197/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 4, 1, 84, 85, 78, 16], ⟨368, true, (15139/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 70, 32, 9, 86, 79, 17], ⟨378, true, (203741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 4, 3, 83, 20, 75, 74], ⟨456, true, (211601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 70, 78, 38, 24, 23, 91], ⟨17, true, (7129/50000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (7129/50000)⟩, ⟨456, true, (211601/1000000)⟩, ⟨378, true, (203741/1000000)⟩, ⟨368, true, (15139/125000)⟩, ⟨689, false, (76197/125000)⟩, ⟨269, true, (7/50)⟩, ⟨689, true, (72967/200000)⟩, ⟨679, true, (19727/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [50, 69, 79, 2, 23, 84], ⟨279, true, (140077/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [47, 70, 71, 33, 79, 78, 77], ⟨457, true, (125657/1000000)⟩⟩, ⟨.polynomial 38, [13, 9], ⟨249, true, (17603/25000)⟩⟩, ⟨.polynomial 39, [14, 10], ⟨289, true, (17603/25000)⟩⟩, ⟨.polynomial 40, [99, 14, 84], ⟨13, true, (16429/50000)⟩⟩, ⟨.polynomial 41, [100, 96, 8], ⟨38, true, (38389/125000)⟩⟩, ⟨.polynomial 42, [100, 6, 78], ⟨15, true, (16429/50000)⟩⟩, ⟨.polynomial 43, [97, 12, 38], ⟨239, true, (354139/1000000)⟩⟩]
def state7 : List Endpoint := [⟨239, true, (354139/1000000)⟩, ⟨15, true, (16429/50000)⟩, ⟨38, true, (38389/125000)⟩, ⟨13, true, (16429/50000)⟩, ⟨289, true, (17603/25000)⟩, ⟨249, true, (17603/25000)⟩, ⟨457, true, (125657/1000000)⟩, ⟨279, true, (140077/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨239, true, (354139/1000000)⟩, ⟨15, true, (16429/50000)⟩, ⟨38, true, (38389/125000)⟩, ⟨13, true, (16429/50000)⟩, ⟨289, true, (17603/25000)⟩, ⟨249, true, (17603/25000)⟩, ⟨457, true, (125657/1000000)⟩, ⟨279, true, (140077/1000000)⟩, ⟨17, true, (7129/50000)⟩, ⟨456, true, (211601/1000000)⟩, ⟨378, true, (203741/1000000)⟩, ⟨368, true, (15139/125000)⟩, ⟨689, false, (76197/125000)⟩, ⟨679, true, (19727/200000)⟩, ⟨16, true, (7129/50000)⟩, ⟨478, true, (21059/200000)⟩, ⟨567, true, (52483/500000)⟩, ⟨468, true, (21059/200000)⟩, ⟨135, false, (52749/62500)⟩, ⟨189, true, (29349/100000)⟩, ⟨24, true, (4532/15625)⟩, ⟨257, true, (60287/500000)⟩, ⟨129, true, (56827/500000)⟩, ⟨248, true, (337/3125)⟩, ⟨357, true, (19719/125000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 21, 22, 23, 25, 27, 34, 37, 44, 45, 47, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [64, 63, 9], ⟨245, true, (397601/1000000)⟩⟩, ⟨.polynomial 44, [22, 8, 52], ⟨259, true, (353651/1000000)⟩⟩, ⟨.polynomial 45, [12, 59, 51], ⟨389, true, (389741/1000000)⟩⟩, ⟨.polynomial 46, [9, 57, 55], ⟨145, true, (311657/1000000)⟩⟩, ⟨.polynomial 47, [20, 55, 17], ⟨569, true, (296601/1000000)⟩⟩, ⟨.polynomial 2, [80, 9, 78, 27, 40], ⟨29, true, (14563/125000)⟩⟩, ⟨.polynomial 4, [70, 4, 11, 69, 44], ⟨269, true, (142569/1000000)⟩⟩, ⟨.polynomial 7, [30, 62, 12, 63, 45], ⟨489, true, (54719/500000)⟩⟩]
def state8 : List Endpoint := [⟨489, true, (54719/500000)⟩, ⟨269, true, (142569/1000000)⟩, ⟨29, true, (14563/125000)⟩, ⟨569, true, (296601/1000000)⟩, ⟨145, true, (311657/1000000)⟩, ⟨389, true, (389741/1000000)⟩, ⟨259, true, (353651/1000000)⟩, ⟨245, true, (397601/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 8, [69, 64, 68, 4, 36], ⟨345, true, (81531/500000)⟩⟩, ⟨.polynomial 8, [70, 65, 69, 5, 42], ⟨148, true, (75383/500000)⟩⟩, ⟨.polynomial 11, [12, 66, 79, 70, 42], ⟨48, true, (65287/500000)⟩⟩, ⟨.polynomial 12, [76, 3, 15, 71, 41], ⟨248, true, (109653/1000000)⟩⟩, ⟨.polynomial 48, [6, 31, 80, 16, 53], ⟨129, true, (59389/500000)⟩⟩, ⟨.polynomial 14, [13, 62, 17, 70, 43], ⟨279, true, (71317/500000)⟩⟩, ⟨.polynomial 18, [73, 88, 15, 80, 17, 77, 61], ⟨126, true, (130669/1000000)⟩⟩, ⟨.polynomial 19, [32, 9, 82, 20, 4, 8, 49], ⟨46, true, (55081/500000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (55081/500000)⟩, ⟨126, true, (130669/1000000)⟩, ⟨279, true, (71317/500000)⟩, ⟨129, true, (59389/500000)⟩, ⟨248, true, (109653/1000000)⟩, ⟨48, true, (65287/500000)⟩, ⟨148, true, (75383/500000)⟩, ⟨345, true, (81531/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [70, 20, 31, 3, 6, 2, 53], ⟨178, true, (56869/500000)⟩⟩, ⟨.polynomial 22, [36, 83, 21, 75, 4, 28, 52], ⟨369, true, (16057/125000)⟩⟩, ⟨.polynomial 24, [38, 69, 23, 88, 12, 24, 62], ⟨257, true, (128391/1000000)⟩⟩, ⟨.polynomial 25, [7, 70, 11, 0, 23, 25, 56], ⟨578, true, (4027/31250)⟩⟩, ⟨.polynomial 26, [92, 70, 21, 77, 23, 71, 38], ⟨79, true, (65619/500000)⟩⟩, ⟨.polynomial 27, [95, 5, 85], ⟨24, true, (148081/500000)⟩⟩, ⟨.polynomial 30, [88, 15, 4], ⟨239, true, (14561/40000)⟩⟩, ⟨.polynomial 32, [4, 9, 74], ⟨259, true, (14561/40000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (14561/40000)⟩, ⟨239, true, (14561/40000)⟩, ⟨24, true, (148081/500000)⟩, ⟨79, true, (65619/500000)⟩, ⟨578, true, (4027/31250)⟩, ⟨257, true, (128391/1000000)⟩, ⟨369, true, (16057/125000)⟩, ⟨178, true, (56869/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 35, [7, 74, 73], ⟨189, true, (149869/500000)⟩⟩, ⟨.polynomial 49, [20, 37], ⟨589, true, (23973/200000)⟩⟩, ⟨.polynomial 37, [17], ⟨135, false, (418469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 91, 11, 101, 29, 92, 87], ⟨368, true, (62539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 86, 42, 99, 17, 88, 18], ⟨468, true, (53543/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [74, 1, 96, 100, 99, 53, 9], ⟨567, true, (10981/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [73, 82, 38, 100, 19, 86, 20], ⟨478, true, (53543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 82, 10, 101, 9, 30, 36], ⟨247, true, (94397/250000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (94397/250000)⟩, ⟨478, true, (53543/500000)⟩, ⟨567, true, (10981/100000)⟩, ⟨468, true, (53543/500000)⟩, ⟨368, true, (62539/500000)⟩, ⟨135, false, (418469/500000)⟩, ⟨589, true, (23973/200000)⟩, ⟨189, true, (149869/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 83, 11, 102, 106, 95, 25], ⟨267, true, (100323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [73, 58, 96, 99, 108, 36, 34], ⟨16, true, (76827/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 92, 19, 100, 33, 25, 30], ⟨456, true, (219671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 93, 20, 101, 21, 92, 85], ⟨679, true, (100333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 94, 21, 102, 40, 33, 11], ⟨689, true, (94543/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 2, 100, 101, 42, 13], ⟨269, true, (143967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [76, 3, 101, 102, 72, 30, 12], ⟨689, false, (608053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 92, 25, 7, 104, 99, 36], ⟨378, true, (110543/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (110543/500000)⟩, ⟨689, false, (608053/1000000)⟩, ⟨269, true, (143967/1000000)⟩, ⟨689, true, (94543/250000)⟩, ⟨679, true, (100333/1000000)⟩, ⟨456, true, (219671/1000000)⟩, ⟨16, true, (76827/500000)⟩, ⟨267, true, (100323/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (110543/500000)⟩, ⟨689, false, (608053/1000000)⟩, ⟨269, true, (143967/1000000)⟩, ⟨689, true, (94543/250000)⟩, ⟨679, true, (100333/1000000)⟩, ⟨16, true, (76827/500000)⟩, ⟨267, true, (100323/1000000)⟩, ⟨247, true, (94397/250000)⟩, ⟨478, true, (53543/500000)⟩, ⟨567, true, (10981/100000)⟩, ⟨468, true, (53543/500000)⟩, ⟨368, true, (62539/500000)⟩, ⟨135, false, (418469/500000)⟩, ⟨189, true, (149869/500000)⟩, ⟨239, true, (14561/40000)⟩, ⟨24, true, (148081/500000)⟩, ⟨257, true, (128391/1000000)⟩, ⟨369, true, (16057/125000)⟩, ⟨178, true, (56869/500000)⟩, ⟨129, true, (59389/500000)⟩, ⟨248, true, (109653/1000000)⟩, ⟨145, true, (311657/1000000)⟩, ⟨245, true, (397601/1000000)⟩, ⟨15, true, (16429/50000)⟩, ⟨13, true, (16429/50000)⟩, ⟨289, true, (17603/25000)⟩, ⟨357, true, (19719/125000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 21, 22, 23, 27, 28, 36, 39, 41, 43, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [36, 3, 2, 63, 22, 57, 56], ⟨456, true, (112341/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 54, 59, 27, 25, 24, 70], ⟨17, true, (76827/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [34, 53, 60, 2, 16, 27], ⟨279, true, (143967/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [31, 54, 55, 21, 24, 60, 59], ⟨457, true, (13139/100000)⟩⟩, ⟨.polynomial 38, [10, 8], ⟨249, true, (353753/500000)⟩⟩, ⟨.polynomial 39, [11, 9], ⟨289, true, (353753/500000)⟩⟩, ⟨.polynomial 40, [78, 11, 65], ⟨13, true, (169827/500000)⟩⟩, ⟨.polynomial 41, [79, 75, 18], ⟨38, true, (155539/500000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (155539/500000)⟩, ⟨13, true, (169827/500000)⟩, ⟨289, true, (353753/500000)⟩, ⟨249, true, (353753/500000)⟩, ⟨457, true, (13139/100000)⟩, ⟨279, true, (143967/1000000)⟩, ⟨17, true, (76827/500000)⟩, ⟨456, true, (112341/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [79, 6, 62], ⟨15, true, (169827/500000)⟩⟩, ⟨.polynomial 43, [76, 11, 26], ⟨239, true, (365423/1000000)⟩⟩, ⟨.polynomial 0, [75, 74, 9], ⟨245, true, (205341/500000)⟩⟩, ⟨.polynomial 44, [27, 8, 64], ⟨259, true, (182679/500000)⟩⟩, ⟨.polynomial 45, [12, 70, 63], ⟨389, true, (203543/500000)⟩⟩, ⟨.polynomial 46, [9, 68, 67], ⟨145, true, (31739/100000)⟩⟩, ⟨.polynomial 47, [23, 67, 18], ⟨569, true, (303143/1000000)⟩⟩, ⟨.polynomial 2, [91, 9, 89, 34, 52], ⟨29, true, (23719/200000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (23719/200000)⟩, ⟨569, true, (303143/1000000)⟩, ⟨145, true, (31739/100000)⟩, ⟨389, true, (203543/500000)⟩, ⟨259, true, (182679/500000)⟩, ⟨245, true, (205341/500000)⟩, ⟨239, true, (365423/1000000)⟩, ⟨15, true, (169827/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [81, 4, 11, 80, 56], ⟨269, true, (144603/1000000)⟩⟩, ⟨.polynomial 7, [37, 73, 12, 74, 57], ⟨489, true, (55069/500000)⟩⟩, ⟨.polynomial 8, [80, 75, 79, 4, 48], ⟨345, true, (164299/1000000)⟩⟩, ⟨.polynomial 8, [81, 76, 80, 5, 54], ⟨148, true, (15191/100000)⟩⟩, ⟨.polynomial 11, [12, 77, 90, 81, 54], ⟨48, true, (26273/200000)⟩⟩, ⟨.polynomial 12, [87, 3, 15, 82, 53], ⟨248, true, (27551/250000)⟩⟩, ⟨.polynomial 48, [6, 35, 91, 16, 65], ⟨129, true, (1887/15625)⟩⟩, ⟨.polynomial 14, [13, 74, 17, 81, 55], ⟨279, true, (36153/250000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (36153/250000)⟩, ⟨129, true, (1887/15625)⟩, ⟨248, true, (27551/250000)⟩, ⟨48, true, (26273/200000)⟩, ⟨148, true, (15191/100000)⟩, ⟨345, true, (164299/1000000)⟩, ⟨489, true, (55069/500000)⟩, ⟨269, true, (144603/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 50, [19, 75, 0, 6, 60], ⟨479, true, (3737/40000)⟩⟩, ⟨.polynomial 18, [85, 100, 16, 92, 18, 89, 74], ⟨126, true, (133099/1000000)⟩⟩, ⟨.polynomial 19, [36, 10, 94, 21, 5, 9, 62], ⟨46, true, (111451/1000000)⟩⟩, ⟨.polynomial 20, [82, 21, 35, 4, 7, 3, 66], ⟨178, true, (23023/200000)⟩⟩, ⟨.polynomial 51, [6, 45, 10, 95, 23, 39, 64], ⟨346, true, (64527/500000)⟩⟩, ⟨.polynomial 22, [42, 96, 23, 88, 6, 40, 66], ⟨369, true, (130393/1000000)⟩⟩, ⟨.polynomial 52, [96, 5, 17, 37, 20, 38, 66], ⟨347, true, (230383/1000000)⟩⟩, ⟨.polynomial 24, [46, 84, 26, 102, 15, 27, 77], ⟨257, true, (6529/50000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (6529/50000)⟩, ⟨347, true, (230383/1000000)⟩, ⟨369, true, (130393/1000000)⟩, ⟨346, true, (64527/500000)⟩, ⟨178, true, (23023/200000)⟩, ⟨46, true, (111451/1000000)⟩, ⟨126, true, (133099/1000000)⟩, ⟨479, true, (3737/40000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [10, 85, 14, 0, 26, 28, 71], ⟨578, true, (16803/125000)⟩⟩, ⟨.polynomial 26, [106, 85, 24, 91, 26, 86, 45], ⟨79, true, (33701/250000)⟩⟩, ⟨.polynomial 27, [109, 7, 99], ⟨24, true, (297451/1000000)⟩⟩, ⟨.polynomial 53, [107, 8, 6], ⟨34, true, (66701/200000)⟩⟩, ⟨.polynomial 30, [103, 19, 6], ⟨239, true, (91999/250000)⟩⟩, ⟨.polynomial 32, [5, 13, 90], ⟨259, true, (5753/15625)⟩⟩, ⟨.polynomial 54, [7, 96, 13], ⟨349, true, (52101/125000)⟩⟩, ⟨.polynomial 55, [94, 14, 91], ⟨149, true, (11177/40000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (11177/40000)⟩, ⟨349, true, (52101/125000)⟩, ⟨259, true, (5753/15625)⟩, ⟨239, true, (91999/250000)⟩, ⟨34, true, (66701/200000)⟩, ⟨24, true, (297451/1000000)⟩, ⟨79, true, (33701/250000)⟩, ⟨578, true, (16803/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨149, true, (11177/40000)⟩, ⟨349, true, (52101/125000)⟩, ⟨259, true, (5753/15625)⟩, ⟨239, true, (91999/250000)⟩, ⟨34, true, (66701/200000)⟩, ⟨24, true, (297451/1000000)⟩, ⟨79, true, (33701/250000)⟩, ⟨578, true, (16803/125000)⟩, ⟨257, true, (6529/50000)⟩, ⟨369, true, (130393/1000000)⟩, ⟨178, true, (23023/200000)⟩, ⟨46, true, (111451/1000000)⟩, ⟨126, true, (133099/1000000)⟩, ⟨479, true, (3737/40000)⟩, ⟨279, true, (36153/250000)⟩, ⟨129, true, (1887/15625)⟩, ⟨248, true, (27551/250000)⟩, ⟨48, true, (26273/200000)⟩, ⟨148, true, (15191/100000)⟩, ⟨345, true, (164299/1000000)⟩, ⟨489, true, (55069/500000)⟩, ⟨269, true, (144603/1000000)⟩, ⟨569, true, (303143/1000000)⟩, ⟨145, true, (31739/100000)⟩, ⟨389, true, (203543/500000)⟩, ⟨245, true, (205341/500000)⟩, ⟨15, true, (169827/500000)⟩, ⟨38, true, (155539/500000)⟩, ⟨13, true, (169827/500000)⟩, ⟨289, true, (353753/500000)⟩, ⟨249, true, (353753/500000)⟩, ⟨457, true, (13139/100000)⟩, ⟨17, true, (76827/500000)⟩, ⟨456, true, (112341/500000)⟩, ⟨689, false, (608053/1000000)⟩, ⟨16, true, (76827/500000)⟩, ⟨357, true, (19719/125000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨24, false, (310367436631/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 38, 39, 41, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [10, 62, 61], ⟨189, true, (60223/200000)⟩⟩, ⟨.polynomial 49, [23, 35], ⟨589, true, (1537/12500)⟩⟩, ⟨.polynomial 37, [21], ⟨135, false, (835701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 77, 14, 86, 30, 78, 74], ⟨368, true, (15709/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [62, 73, 39, 85, 21, 75, 22], ⟨468, true, (26843/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [62, 1, 82, 86, 85, 41, 12], ⟨567, true, (110739/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 70, 38, 86, 23, 73, 24], ⟨478, true, (26843/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [61, 70, 13, 87, 12, 32, 37], ⟨247, true, (382287/1000000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (382287/1000000)⟩, ⟨478, true, (26843/250000)⟩, ⟨567, true, (110739/1000000)⟩, ⟨468, true, (26843/250000)⟩, ⟨368, true, (15709/125000)⟩, ⟨135, false, (835701/1000000)⟩, ⟨589, true, (1537/12500)⟩, ⟨189, true, (60223/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [62, 71, 14, 88, 91, 81, 29], ⟨267, true, (6289/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 46, 82, 85, 93, 37, 35], ⟨16, true, (31301/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 79, 22, 86, 40, 11, 10], ⟨469, true, (371727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 80, 23, 87, 25, 79, 73], ⟨679, true, (161/1600)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 81, 24, 88, 41, 36, 11], ⟨689, true, (38357/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 46, 86, 87, 43, 15], ⟨269, true, (28997/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [64, 47, 87, 88, 60, 34, 12], ⟨689, false, (303771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 4, 1, 89, 31, 44], ⟨268, true, (93483/1000000)⟩⟩]
def state19 : List Endpoint := [⟨268, true, (93483/1000000)⟩, ⟨689, false, (303771/500000)⟩, ⟨269, true, (28997/200000)⟩, ⟨689, true, (38357/100000)⟩, ⟨679, true, (161/1600)⟩, ⟨469, true, (371727/1000000)⟩, ⟨16, true, (31301/200000)⟩, ⟨267, true, (6289/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 5, 2, 90, 91, 87, 40], ⟨368, true, (126391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 30, 31, 9, 92, 88, 41], ⟨378, true, (11513/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 5, 4, 2, 43, 85, 84], ⟨456, true, (116149/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [62, 82, 87, 55, 47, 45, 97], ⟨17, true, (31301/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [62, 81, 88, 2, 23, 49], ⟨279, true, (72479/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 85, 86, 52, 25, 103, 49], ⟨37, true, (368471/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [60, 83, 84, 32, 45, 89, 88], ⟨457, true, (132397/1000000)⟩⟩, ⟨.polynomial 38, [14, 11], ⟨249, true, (708099/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (708099/1000000)⟩, ⟨457, true, (132397/1000000)⟩, ⟨37, true, (368471/1000000)⟩, ⟨279, true, (72479/500000)⟩, ⟨17, true, (31301/200000)⟩, ⟨456, true, (116149/500000)⟩, ⟨378, true, (11513/50000)⟩, ⟨368, true, (126391/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨249, true, (708099/1000000)⟩, ⟨457, true, (132397/1000000)⟩, ⟨37, true, (368471/1000000)⟩, ⟨279, true, (72479/500000)⟩, ⟨17, true, (31301/200000)⟩, ⟨456, true, (116149/500000)⟩, ⟨378, true, (11513/50000)⟩, ⟨368, true, (126391/1000000)⟩, ⟨268, true, (93483/1000000)⟩, ⟨689, false, (303771/500000)⟩, ⟨269, true, (28997/200000)⟩, ⟨679, true, (161/1600)⟩, ⟨16, true, (31301/200000)⟩, ⟨267, true, (6289/62500)⟩, ⟨247, true, (382287/1000000)⟩, ⟨478, true, (26843/250000)⟩, ⟨567, true, (110739/1000000)⟩, ⟨468, true, (26843/250000)⟩, ⟨135, false, (835701/1000000)⟩, ⟨589, true, (1537/12500)⟩, ⟨189, true, (60223/200000)⟩, ⟨24, true, (297451/1000000)⟩, ⟨257, true, (6529/50000)⟩, ⟨369, true, (130393/1000000)⟩, ⟨129, true, (1887/15625)⟩, ⟨248, true, (27551/250000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 29, 32, 33, 39, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [13, 11], ⟨289, true, (708099/1000000)⟩⟩, ⟨.polynomial 56, [72, 66, 9], ⟨28, true, (279483/1000000)⟩⟩, ⟨.polynomial 40, [71, 14, 59], ⟨13, true, (68501/200000)⟩⟩, ⟨.polynomial 41, [72, 68, 10], ⟨38, true, (312391/1000000)⟩⟩, ⟨.polynomial 42, [72, 8, 56], ⟨15, true, (68501/200000)⟩⟩, ⟨.polynomial 43, [69, 15, 28], ⟨239, true, (184189/500000)⟩⟩, ⟨.polynomial 0, [68, 67, 11], ⟨245, true, (209149/500000)⟩⟩, ⟨.polynomial 44, [29, 10, 58], ⟨259, true, (184269/500000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (184269/500000)⟩, ⟨245, true, (209149/500000)⟩, ⟨239, true, (184189/500000)⟩, ⟨15, true, (68501/200000)⟩, ⟨38, true, (312391/1000000)⟩, ⟨13, true, (68501/200000)⟩, ⟨28, true, (279483/1000000)⟩, ⟨289, true, (708099/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [14, 64, 57], ⟨389, true, (20813/50000)⟩⟩, ⟨.polynomial 46, [10, 62, 61], ⟨145, true, (318397/1000000)⟩⟩, ⟨.polynomial 47, [26, 61, 21], ⟨569, true, (76091/250000)⟩⟩, ⟨.polynomial 2, [83, 10, 9, 35, 47], ⟨29, true, (119397/1000000)⟩⟩, ⟨.polynomial 4, [74, 4, 12, 73, 51], ⟨269, true, (145111/1000000)⟩⟩, ⟨.polynomial 7, [38, 67, 13, 68, 52], ⟨489, true, (110293/1000000)⟩⟩, ⟨.polynomial 8, [74, 69, 73, 4, 43], ⟨345, true, (164517/1000000)⟩⟩, ⟨.polynomial 8, [75, 70, 74, 5, 49], ⟨148, true, (152111/1000000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (152111/1000000)⟩, ⟨345, true, (164517/1000000)⟩, ⟨489, true, (110293/1000000)⟩, ⟨269, true, (145111/1000000)⟩, ⟨29, true, (119397/1000000)⟩, ⟨569, true, (76091/250000)⟩, ⟨145, true, (318397/1000000)⟩, ⟨389, true, (20813/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [12, 71, 83, 75, 49], ⟨48, true, (131627/1000000)⟩⟩, ⟨.polynomial 12, [80, 3, 16, 76, 48], ⟨248, true, (22061/200000)⟩⟩, ⟨.polynomial 57, [0, 37, 17, 73, 55], ⟨489, true, (110699/1000000)⟩⟩, ⟨.polynomial 48, [7, 39, 85, 18, 61], ⟨129, true, (30329/250000)⟩⟩, ⟨.polynomial 14, [14, 69, 19, 76, 51], ⟨279, true, (14509/100000)⟩⟩, ⟨.polynomial 50, [21, 70, 0, 2, 56], ⟨479, true, (93641/1000000)⟩⟩, ⟨.polynomial 18, [80, 93, 17, 86, 19, 83, 70], ⟨126, true, (33431/250000)⟩⟩, ⟨.polynomial 19, [40, 11, 88, 23, 6, 10, 58], ⟨46, true, (111771/1000000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (111771/1000000)⟩, ⟨126, true, (33431/250000)⟩, ⟨479, true, (93641/1000000)⟩, ⟨279, true, (14509/100000)⟩, ⟨129, true, (30329/250000)⟩, ⟨489, true, (110699/1000000)⟩, ⟨248, true, (22061/200000)⟩, ⟨48, true, (131627/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [77, 23, 39, 4, 8, 3, 62], ⟨178, true, (115401/1000000)⟩⟩, ⟨.polynomial 51, [7, 48, 6, 89, 25, 32, 60], ⟨346, true, (130521/1000000)⟩⟩, ⟨.polynomial 22, [46, 90, 25, 83, 6, 33, 62], ⟨369, true, (65443/500000)⟩⟩, ⟨.polynomial 52, [90, 5, 18, 41, 21, 42, 62], ⟨347, true, (59271/250000)⟩⟩, ⟨.polynomial 24, [49, 79, 28, 96, 16, 29, 73], ⟨257, true, (6553/50000)⟩⟩, ⟨.polynomial 25, [11, 80, 10, 0, 28, 30, 67], ⟨578, true, (33871/250000)⟩⟩, ⟨.polynomial 26, [100, 80, 25, 86, 27, 81, 48], ⟨79, true, (67819/500000)⟩⟩, ⟨.polynomial 58, [101, 80, 99, 22, 33, 50, 73], ⟨357, true, (159283/1000000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (159283/1000000)⟩, ⟨79, true, (67819/500000)⟩, ⟨578, true, (33871/250000)⟩, ⟨257, true, (6553/50000)⟩, ⟨347, true, (59271/250000)⟩, ⟨369, true, (65443/500000)⟩, ⟨346, true, (130521/1000000)⟩, ⟨178, true, (115401/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [103, 8, 94], ⟨24, true, (297771/1000000)⟩⟩, ⟨.polynomial 53, [102, 9, 7], ⟨34, true, (83823/250000)⟩⟩, ⟨.polynomial 30, [98, 21, 7], ⟨239, true, (368997/1000000)⟩⟩, ⟨.polynomial 32, [6, 14, 86], ⟨259, true, (7383/20000)⟩⟩, ⟨.polynomial 54, [8, 92, 14], ⟨349, true, (16949/40000)⟩⟩, ⟨.polynomial 55, [90, 15, 87], ⟨149, true, (279641/1000000)⟩⟩, ⟨.polynomial 35, [13, 88, 87], ⟨189, true, (301401/1000000)⟩⟩, ⟨.polynomial 49, [28, 48], ⟨589, true, (123607/1000000)⟩⟩]
def state25 : List Endpoint := [⟨589, true, (123607/1000000)⟩, ⟨189, true, (301401/1000000)⟩, ⟨149, true, (279641/1000000)⟩, ⟨349, true, (16949/40000)⟩, ⟨259, true, (7383/20000)⟩, ⟨239, true, (368997/1000000)⟩, ⟨34, true, (83823/250000)⟩, ⟨24, true, (297771/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [25], ⟨135, false, (835483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 98, 53, 110, 24, 100, 25], ⟨468, true, (107441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [88, 49, 107, 111, 110, 10, 12], ⟨567, true, (111171/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [87, 95, 47, 111, 26, 98, 27], ⟨478, true, (107441/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [87, 95, 13, 112, 11, 37, 44], ⟨247, true, (38437/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [88, 96, 14, 113, 116, 106, 32], ⟨267, true, (100699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [87, 72, 107, 110, 118, 43, 41], ⟨16, true, (157239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 104, 24, 111, 47, 10, 9], ⟨469, true, (373559/1000000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (373559/1000000)⟩, ⟨16, true, (157239/1000000)⟩, ⟨267, true, (100699/1000000)⟩, ⟨247, true, (38437/100000)⟩, ⟨478, true, (107441/1000000)⟩, ⟨567, true, (111171/1000000)⟩, ⟨468, true, (107441/1000000)⟩, ⟨135, false, (835483/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨469, true, (373559/1000000)⟩, ⟨16, true, (157239/1000000)⟩, ⟨267, true, (100699/1000000)⟩, ⟨247, true, (38437/100000)⟩, ⟨478, true, (107441/1000000)⟩, ⟨567, true, (111171/1000000)⟩, ⟨468, true, (107441/1000000)⟩, ⟨135, false, (835483/1000000)⟩, ⟨589, true, (123607/1000000)⟩, ⟨189, true, (301401/1000000)⟩, ⟨259, true, (7383/20000)⟩, ⟨239, true, (368997/1000000)⟩, ⟨34, true, (83823/250000)⟩, ⟨24, true, (297771/1000000)⟩, ⟨357, true, (159283/1000000)⟩, ⟨257, true, (6553/50000)⟩, ⟨369, true, (65443/500000)⟩, ⟨178, true, (115401/1000000)⟩, ⟨126, true, (33431/250000)⟩, ⟨479, true, (93641/1000000)⟩, ⟨279, true, (14509/100000)⟩, ⟨129, true, (30329/250000)⟩, ⟨489, true, (110699/1000000)⟩, ⟨248, true, (22061/200000)⟩, ⟨145, true, (318397/1000000)⟩, ⟨389, true, (20813/50000)⟩, ⟨245, true, (209149/500000)⟩, ⟨15, true, (68501/200000)⟩, ⟨13, true, (68501/200000)⟩, ⟨289, true, (708099/1000000)⟩, ⟨249, true, (708099/1000000)⟩, ⟨457, true, (132397/1000000)⟩, ⟨456, true, (116149/500000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 21, 23, 25, 26, 27, 28, 29, 30, 38, 39, 41, 43, 45, 47, 48, 49, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 64, 18, 71, 20, 63, 57], ⟨679, true, (12587/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [48, 65, 19, 72, 30, 26, 10], ⟨689, true, (192947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 34, 70, 71, 32, 12], ⟨269, true, (72597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [49, 35, 71, 72, 45, 25, 11], ⟨689, false, (607379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [49, 4, 1, 73, 27, 33], ⟨268, true, (93589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 5, 2, 74, 75, 71, 30], ⟨368, true, (127367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 25, 26, 9, 76, 72, 31], ⟨378, true, (235039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [49, 5, 4, 2, 33, 69, 68], ⟨456, true, (118251/500000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (118251/500000)⟩, ⟨378, true, (235039/1000000)⟩, ⟨368, true, (127367/1000000)⟩, ⟨268, true, (93589/1000000)⟩, ⟨689, false, (607379/1000000)⟩, ⟨269, true, (72597/500000)⟩, ⟨689, true, (192947/500000)⟩, ⟨679, true, (12587/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 66, 71, 22, 36, 35, 81], ⟨17, true, (157239/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [47, 65, 72, 2, 20, 38], ⟨279, true, (145173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 69, 70, 41, 22, 87, 38], ⟨37, true, (370223/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [45, 67, 68, 28, 35, 73, 72], ⟨457, true, (66287/500000)⟩⟩, ⟨.polynomial 38, [14, 11], ⟨249, true, (141649/200000)⟩⟩, ⟨.polynomial 39, [15, 12], ⟨289, true, (141649/200000)⟩⟩, ⟨.polynomial 56, [92, 86, 9], ⟨28, true, (279589/1000000)⟩⟩, ⟨.polynomial 40, [91, 16, 79], ⟨13, true, (343239/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (343239/1000000)⟩, ⟨28, true, (279589/1000000)⟩, ⟨289, true, (141649/200000)⟩, ⟨249, true, (141649/200000)⟩, ⟨457, true, (66287/500000)⟩, ⟨37, true, (370223/1000000)⟩, ⟨279, true, (145173/1000000)⟩, ⟨17, true, (157239/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [92, 88, 10], ⟨38, true, (313367/1000000)⟩⟩, ⟨.polynomial 42, [92, 8, 76], ⟨15, true, (343239/1000000)⟩⟩, ⟨.polynomial 43, [89, 15, 34], ⟨239, true, (9227/25000)⟩⟩, ⟨.polynomial 0, [88, 87, 11], ⟨245, true, (211251/500000)⟩⟩, ⟨.polynomial 44, [35, 10, 78], ⟨259, true, (369233/1000000)⟩⟩, ⟨.polynomial 45, [14, 84, 77], ⟨389, true, (421039/1000000)⟩⟩, ⟨.polynomial 46, [10, 82, 81], ⟨145, true, (159287/500000)⟩⟩, ⟨.polynomial 47, [28, 81, 22], ⟨569, true, (304867/1000000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (304867/1000000)⟩, ⟨145, true, (159287/500000)⟩, ⟨389, true, (421039/1000000)⟩, ⟨259, true, (369233/1000000)⟩, ⟨245, true, (211251/500000)⟩, ⟨239, true, (9227/25000)⟩, ⟨15, true, (343239/1000000)⟩, ⟨38, true, (313367/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 2, [103, 10, 9, 45, 67], ⟨29, true, (29903/250000)⟩⟩, ⟨.polynomial 4, [94, 4, 12, 93, 71], ⟨269, true, (5809/40000)⟩⟩, ⟨.polynomial 8, [93, 88, 92, 3, 62], ⟨345, true, (32911/200000)⟩⟩, ⟨.polynomial 8, [94, 89, 93, 4, 68], ⟨148, true, (76073/500000)⟩⟩, ⟨.polynomial 11, [11, 90, 102, 94, 68], ⟨48, true, (65911/500000)⟩⟩, ⟨.polynomial 12, [99, 51, 15, 95, 67], ⟨248, true, (110379/1000000)⟩⟩, ⟨.polynomial 57, [0, 38, 16, 92, 74], ⟨489, true, (11083/100000)⟩⟩, ⟨.polynomial 48, [6, 40, 104, 17, 80], ⟨129, true, (2429/20000)⟩⟩]
def state30 : List Endpoint := [⟨129, true, (2429/20000)⟩, ⟨489, true, (11083/100000)⟩, ⟨248, true, (110379/1000000)⟩, ⟨48, true, (65911/500000)⟩, ⟨148, true, (76073/500000)⟩, ⟨345, true, (32911/200000)⟩, ⟨269, true, (5809/40000)⟩, ⟨29, true, (29903/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨129, true, (2429/20000)⟩, ⟨489, true, (11083/100000)⟩, ⟨248, true, (110379/1000000)⟩, ⟨48, true, (65911/500000)⟩, ⟨148, true, (76073/500000)⟩, ⟨345, true, (32911/200000)⟩, ⟨269, true, (5809/40000)⟩, ⟨29, true, (29903/250000)⟩, ⟨569, true, (304867/1000000)⟩, ⟨145, true, (159287/500000)⟩, ⟨389, true, (421039/1000000)⟩, ⟨245, true, (211251/500000)⟩, ⟨239, true, (9227/25000)⟩, ⟨15, true, (343239/1000000)⟩, ⟨13, true, (343239/1000000)⟩, ⟨289, true, (141649/200000)⟩, ⟨249, true, (141649/200000)⟩, ⟨457, true, (66287/500000)⟩, ⟨37, true, (370223/1000000)⟩, ⟨17, true, (157239/1000000)⟩, ⟨456, true, (118251/500000)⟩, ⟨368, true, (127367/1000000)⟩, ⟨689, false, (607379/1000000)⟩, ⟨16, true, (157239/1000000)⟩, ⟨247, true, (38437/100000)⟩, ⟨478, true, (107441/1000000)⟩, ⟨468, true, (107441/1000000)⟩, ⟨135, false, (835483/1000000)⟩, ⟨589, true, (123607/1000000)⟩, ⟨189, true, (301401/1000000)⟩, ⟨24, true, (297771/1000000)⟩, ⟨369, true, (65443/500000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 26, 28, 33, 35, 36, 38, 39, 40, 41, 45, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [12, 55, 15, 62, 37], ⟨279, true, (36301/250000)⟩⟩, ⟨.polynomial 50, [17, 56, 0, 2, 42], ⟨479, true, (93693/1000000)⟩⟩, ⟨.polynomial 18, [66, 79, 15, 72, 16, 69, 56], ⟨126, true, (26777/200000)⟩⟩, ⟨.polynomial 19, [29, 10, 74, 19, 6, 9, 44], ⟨46, true, (1748/15625)⟩⟩, ⟨.polynomial 20, [63, 19, 29, 4, 8, 3, 48], ⟨178, true, (28867/250000)⟩⟩, ⟨.polynomial 51, [7, 36, 6, 75, 21, 26, 46], ⟨346, true, (131419/1000000)⟩⟩, ⟨.polynomial 22, [35, 76, 21, 69, 6, 27, 48], ⟨369, true, (16387/125000)⟩⟩, ⟨.polynomial 52, [76, 5, 17, 31, 19, 32, 48], ⟨347, true, (30037/125000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (30037/125000)⟩, ⟨369, true, (16387/125000)⟩, ⟨346, true, (131419/1000000)⟩, ⟨178, true, (28867/250000)⟩, ⟨46, true, (1748/15625)⟩, ⟨126, true, (26777/200000)⟩, ⟨479, true, (93693/1000000)⟩, ⟨279, true, (36301/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 24, [38, 65, 24, 82, 15, 25, 59], ⟨257, true, (32793/250000)⟩⟩, ⟨.polynomial 25, [11, 66, 10, 0, 24, 26, 53], ⟨578, true, (135691/1000000)⟩⟩, ⟨.polynomial 26, [86, 66, 23, 72, 24, 67, 37], ⟨79, true, (33959/250000)⟩⟩, ⟨.polynomial 58, [87, 66, 85, 21, 29, 39, 59], ⟨357, true, (32071/200000)⟩⟩, ⟨.polynomial 27, [89, 8, 80], ⟨24, true, (18617/62500)⟩⟩, ⟨.polynomial 53, [88, 9, 7], ⟨34, true, (336291/1000000)⟩⟩, ⟨.polynomial 30, [84, 20, 7], ⟨239, true, (369321/1000000)⟩⟩, ⟨.polynomial 32, [6, 14, 72], ⟨259, true, (11543/31250)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (11543/31250)⟩, ⟨239, true, (369321/1000000)⟩, ⟨34, true, (336291/1000000)⟩, ⟨24, true, (18617/62500)⟩, ⟨357, true, (32071/200000)⟩, ⟨79, true, (33959/250000)⟩, ⟨578, true, (135691/1000000)⟩, ⟨257, true, (32793/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 54, [8, 78, 14], ⟨349, true, (426989/1000000)⟩⟩, ⟨.polynomial 55, [76, 15, 73], ⟨149, true, (279693/1000000)⟩⟩, ⟨.polynomial 35, [13, 74, 73], ⟨189, true, (75367/250000)⟩⟩, ⟨.polynomial 49, [27, 41], ⟨589, true, (6193/50000)⟩⟩, ⟨.polynomial 59, [29], ⟨134, false, (340713/500000)⟩⟩, ⟨.polynomial 37, [26], ⟨135, false, (167089/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 85, 45, 97, 25, 87, 26], ⟨468, true, (4299/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [75, 44, 94, 98, 97, 11, 13], ⟨567, true, (22277/200000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (22277/200000)⟩, ⟨468, true, (4299/40000)⟩, ⟨135, false, (167089/200000)⟩, ⟨134, false, (340713/500000)⟩, ⟨589, true, (6193/50000)⟩, ⟨189, true, (75367/250000)⟩, ⟨149, true, (279693/1000000)⟩, ⟨349, true, (426989/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 82, 43, 98, 27, 85, 28], ⟨478, true, (4299/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 82, 14, 99, 12, 36, 41], ⟨247, true, (385401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 83, 15, 100, 103, 93, 32], ⟨267, true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [74, 59, 94, 97, 105, 41, 40], ⟨16, true, (39357/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 91, 25, 98, 44, 11, 10], ⟨469, true, (74869/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 92, 26, 99, 28, 91, 85], ⟨679, true, (100713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 93, 27, 100, 45, 40, 11], ⟨689, true, (77401/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [76, 51, 98, 99, 47, 15], ⟨269, true, (36311/250000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (36311/250000)⟩, ⟨689, true, (77401/200000)⟩, ⟨679, true, (100713/1000000)⟩, ⟨469, true, (74869/200000)⟩, ⟨16, true, (39357/250000)⟩, ⟨267, true, (25179/250000)⟩, ⟨247, true, (385401/1000000)⟩, ⟨478, true, (4299/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [77, 52, 99, 100, 73, 33, 12], ⟨689, false, (607327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [77, 4, 1, 101, 35, 48], ⟨268, true, (93623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 5, 2, 102, 103, 99, 44], ⟨368, true, (1023/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 33, 34, 9, 104, 100, 45], ⟨378, true, (118763/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 5, 4, 2, 47, 97, 96], ⟨456, true, (9551/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [75, 94, 99, 25, 51, 50, 109], ⟨17, true, (39357/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 93, 100, 2, 23, 53], ⟨279, true, (145237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 97, 98, 56, 25, 115, 53], ⟨37, true, (185497/500000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (185497/500000)⟩, ⟨279, true, (145237/1000000)⟩, ⟨17, true, (39357/250000)⟩, ⟨456, true, (9551/40000)⟩, ⟨378, true, (118763/500000)⟩, ⟨368, true, (1023/8000)⟩, ⟨268, true, (93623/1000000)⟩, ⟨689, false, (607327/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (185497/500000)⟩, ⟨279, true, (145237/1000000)⟩, ⟨17, true, (39357/250000)⟩, ⟨456, true, (9551/40000)⟩, ⟨378, true, (118763/500000)⟩, ⟨368, true, (1023/8000)⟩, ⟨268, true, (93623/1000000)⟩, ⟨689, false, (607327/1000000)⟩, ⟨269, true, (36311/250000)⟩, ⟨679, true, (100713/1000000)⟩, ⟨16, true, (39357/250000)⟩, ⟨267, true, (25179/250000)⟩, ⟨247, true, (385401/1000000)⟩, ⟨478, true, (4299/40000)⟩, ⟨567, true, (22277/200000)⟩, ⟨468, true, (4299/40000)⟩, ⟨135, false, (167089/200000)⟩, ⟨134, false, (340713/500000)⟩, ⟨589, true, (6193/50000)⟩, ⟨189, true, (75367/250000)⟩, ⟨34, true, (336291/1000000)⟩, ⟨24, true, (18617/62500)⟩, ⟨257, true, (32793/250000)⟩, ⟨369, true, (16387/125000)⟩, ⟨178, true, (28867/250000)⟩, ⟨129, true, (2429/20000)⟩, ⟨489, true, (11083/100000)⟩, ⟨145, true, (159287/500000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 31, 33, 35, 40, 41, 49, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [29, 51, 52, 24, 27, 57, 56], ⟨457, true, (26521/200000)⟩⟩, ⟨.polynomial 38, [12, 10], ⟨249, true, (708279/1000000)⟩⟩, ⟨.polynomial 39, [13, 11], ⟨289, true, (708279/1000000)⟩⟩, ⟨.polynomial 56, [76, 70, 9], ⟨28, true, (279623/1000000)⟩⟩, ⟨.polynomial 40, [75, 14, 63], ⟨13, true, (85857/250000)⟩⟩, ⟨.polynomial 41, [76, 72, 10], ⟨38, true, (2511/8000)⟩⟩, ⟨.polynomial 42, [76, 8, 60], ⟨15, true, (85857/250000)⟩⟩, ⟨.polynomial 43, [73, 15, 30], ⟨239, true, (18467/50000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (18467/50000)⟩, ⟨15, true, (85857/250000)⟩, ⟨38, true, (2511/8000)⟩, ⟨13, true, (85857/250000)⟩, ⟨28, true, (279623/1000000)⟩, ⟨289, true, (708279/1000000)⟩, ⟨249, true, (708279/1000000)⟩, ⟨457, true, (26521/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 0, [72, 71, 11], ⟨245, true, (16991/40000)⟩⟩, ⟨.polynomial 44, [31, 10, 62], ⟨259, true, (369409/1000000)⟩⟩, ⟨.polynomial 45, [14, 68, 61], ⟨389, true, (211763/500000)⟩⟩, ⟨.polynomial 46, [10, 66, 65], ⟨145, true, (63721/200000)⟩⟩, ⟨.polynomial 47, [26, 65, 21], ⟨569, true, (152549/500000)⟩⟩, ⟨.polynomial 2, [87, 10, 9, 38, 51], ⟨29, true, (59833/500000)⟩⟩, ⟨.polynomial 4, [78, 4, 12, 77, 55], ⟨269, true, (145253/1000000)⟩⟩, ⟨.polynomial 8, [77, 72, 76, 3, 46], ⟨345, true, (82281/500000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (82281/500000)⟩, ⟨269, true, (145253/1000000)⟩, ⟨29, true, (59833/500000)⟩, ⟨569, true, (152549/500000)⟩, ⟨145, true, (63721/200000)⟩, ⟨389, true, (211763/500000)⟩, ⟨259, true, (369409/1000000)⟩, ⟨245, true, (16991/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 8, [78, 73, 77, 4, 52], ⟨148, true, (19019/125000)⟩⟩, ⟨.polynomial 60, [12, 5, 10, 79, 33], ⟨14, true, (39189/125000)⟩⟩, ⟨.polynomial 11, [12, 75, 87, 79, 53], ⟨48, true, (131923/1000000)⟩⟩, ⟨.polynomial 12, [84, 45, 16, 80, 52], ⟨248, true, (110401/1000000)⟩⟩, ⟨.polynomial 57, [0, 38, 17, 77, 59], ⟨489, true, (110877/1000000)⟩⟩, ⟨.polynomial 48, [7, 40, 89, 18, 65], ⟨129, true, (121483/1000000)⟩⟩, ⟨.polynomial 14, [14, 73, 19, 80, 55], ⟨279, true, (36311/250000)⟩⟩, ⟨.polynomial 50, [21, 74, 0, 2, 60], ⟨479, true, (93709/1000000)⟩⟩]
def state38 : List Endpoint := [⟨479, true, (93709/1000000)⟩, ⟨279, true, (36311/250000)⟩, ⟨129, true, (121483/1000000)⟩, ⟨489, true, (110877/1000000)⟩, ⟨248, true, (110401/1000000)⟩, ⟨48, true, (131923/1000000)⟩, ⟨14, true, (39189/125000)⟩, ⟨148, true, (19019/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 18, [84, 97, 17, 90, 19, 87, 74], ⟨126, true, (133927/1000000)⟩⟩, ⟨.polynomial 19, [40, 11, 92, 23, 6, 10, 62], ⟨46, true, (27977/250000)⟩⟩, ⟨.polynomial 20, [81, 23, 39, 4, 9, 3, 66], ⟨178, true, (3609/31250)⟩⟩, ⟨.polynomial 51, [7, 50, 6, 93, 25, 32, 64], ⟨346, true, (13187/100000)⟩⟩, ⟨.polynomial 22, [47, 94, 25, 87, 6, 33, 66], ⟨369, true, (131187/1000000)⟩⟩, ⟨.polynomial 52, [94, 5, 18, 41, 21, 42, 66], ⟨347, true, (48387/200000)⟩⟩, ⟨.polynomial 24, [51, 83, 28, 100, 16, 29, 77], ⟨257, true, (82/625)⟩⟩, ⟨.polynomial 25, [11, 84, 10, 0, 28, 30, 71], ⟨578, true, (67867/500000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (67867/500000)⟩, ⟨257, true, (82/625)⟩, ⟨347, true, (48387/200000)⟩, ⟨369, true, (131187/1000000)⟩, ⟨346, true, (13187/100000)⟩, ⟨178, true, (3609/31250)⟩, ⟨46, true, (27977/250000)⟩, ⟨126, true, (133927/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [52, 84, 14, 90, 27, 8, 49], ⟨79, true, (16989/125000)⟩⟩, ⟨.polynomial 58, [105, 84, 103, 22, 33, 51, 77], ⟨357, true, (20107/125000)⟩⟩, ⟨.polynomial 27, [107, 8, 98], ⟨24, true, (74477/250000)⟩⟩, ⟨.polynomial 53, [106, 9, 7], ⟨34, true, (168389/500000)⟩⟩, ⟨.polynomial 30, [102, 21, 7], ⟨239, true, (2309/6250)⟩⟩, ⟨.polynomial 32, [6, 14, 90], ⟨259, true, (92361/250000)⟩⟩, ⟨.polynomial 54, [8, 96, 14], ⟨349, true, (107161/250000)⟩⟩, ⟨.polynomial 55, [94, 15, 91], ⟨149, true, (279709/1000000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (279709/1000000)⟩, ⟨349, true, (107161/250000)⟩, ⟨259, true, (92361/250000)⟩, ⟨239, true, (2309/6250)⟩, ⟨34, true, (168389/500000)⟩, ⟨24, true, (74477/250000)⟩, ⟨357, true, (20107/125000)⟩, ⟨79, true, (16989/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨149, true, (279709/1000000)⟩, ⟨349, true, (107161/250000)⟩, ⟨259, true, (92361/250000)⟩, ⟨239, true, (2309/6250)⟩, ⟨34, true, (168389/500000)⟩, ⟨24, true, (74477/250000)⟩, ⟨357, true, (20107/125000)⟩, ⟨79, true, (16989/125000)⟩, ⟨578, true, (67867/500000)⟩, ⟨257, true, (82/625)⟩, ⟨369, true, (131187/1000000)⟩, ⟨178, true, (3609/31250)⟩, ⟨126, true, (133927/1000000)⟩, ⟨479, true, (93709/1000000)⟩, ⟨279, true, (36311/250000)⟩, ⟨129, true, (121483/1000000)⟩, ⟨489, true, (110877/1000000)⟩, ⟨248, true, (110401/1000000)⟩, ⟨48, true, (131923/1000000)⟩, ⟨148, true, (19019/125000)⟩, ⟨345, true, (82281/500000)⟩, ⟨269, true, (145253/1000000)⟩, ⟨569, true, (152549/500000)⟩, ⟨145, true, (63721/200000)⟩, ⟨389, true, (211763/500000)⟩, ⟨245, true, (16991/40000)⟩, ⟨15, true, (85857/250000)⟩, ⟨13, true, (85857/250000)⟩, ⟨289, true, (708279/1000000)⟩, ⟨249, true, (708279/1000000)⟩, ⟨457, true, (26521/200000)⟩, ⟨17, true, (39357/250000)⟩, ⟨456, true, (9551/40000)⟩, ⟨368, true, (1023/8000)⟩, ⟨689, false, (607327/1000000)⟩, ⟨16, true, (39357/250000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33, 35, 37, 38, 39, 42, 43, 45, 47, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [11, 60, 59], ⟨189, true, (18843/62500)⟩⟩, ⟨.polynomial 49, [23, 35], ⟨589, true, (123969/1000000)⟩⟩, ⟨.polynomial 59, [25], ⟨134, false, (136279/200000)⟩⟩, ⟨.polynomial 37, [23], ⟨135, false, (417719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 71, 39, 83, 22, 73, 23], ⟨468, true, (10749/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [61, 38, 80, 84, 83, 11, 13], ⟨567, true, (27869/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [60, 68, 37, 84, 24, 71, 25], ⟨478, true, (10749/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [60, 68, 14, 85, 12, 32, 36], ⟨247, true, (77187/200000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (77187/200000)⟩, ⟨478, true, (10749/100000)⟩, ⟨567, true, (27869/250000)⟩, ⟨468, true, (10749/100000)⟩, ⟨135, false, (417719/500000)⟩, ⟨134, false, (136279/200000)⟩, ⟨589, true, (123969/1000000)⟩, ⟨189, true, (18843/62500)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 69, 15, 86, 89, 79, 29], ⟨267, true, (1259/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 45, 80, 83, 91, 36, 35], ⟨16, true, (157477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 77, 22, 84, 39, 11, 10], ⟨469, true, (187361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 78, 23, 85, 25, 77, 71], ⟨679, true, (100719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 79, 24, 86, 40, 36, 11], ⟨689, true, (9689/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 45, 84, 85, 42, 15], ⟨269, true, (72629/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [63, 46, 85, 86, 59, 30, 12], ⟨689, false, (303653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 4, 1, 87, 32, 43], ⟨268, true, (1463/15625)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (1463/15625)⟩, ⟨689, false, (303653/500000)⟩, ⟨269, true, (72629/500000)⟩, ⟨689, true, (9689/25000)⟩, ⟨679, true, (100719/1000000)⟩, ⟨469, true, (187361/500000)⟩, ⟨16, true, (157477/1000000)⟩, ⟨267, true, (1259/12500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 5, 2, 88, 89, 85, 40], ⟨368, true, (128139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 30, 31, 9, 90, 86, 41], ⟨378, true, (238823/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 5, 4, 2, 43, 83, 82], ⟨456, true, (239991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 80, 85, 25, 46, 45, 95], ⟨17, true, (157477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [61, 79, 86, 2, 23, 48], ⟨279, true, (145257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 83, 84, 51, 25, 101, 48], ⟨37, true, (371329/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [59, 81, 82, 33, 45, 87, 86], ⟨457, true, (13261/100000)⟩⟩, ⟨.polynomial 38, [14, 11], ⟨249, true, (708289/1000000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (708289/1000000)⟩, ⟨457, true, (13261/100000)⟩, ⟨37, true, (371329/1000000)⟩, ⟨279, true, (145257/1000000)⟩, ⟨17, true, (157477/1000000)⟩, ⟨456, true, (239991/1000000)⟩, ⟨378, true, (238823/1000000)⟩, ⟨368, true, (128139/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨249, true, (708289/1000000)⟩, ⟨457, true, (13261/100000)⟩, ⟨37, true, (371329/1000000)⟩, ⟨279, true, (145257/1000000)⟩, ⟨17, true, (157477/1000000)⟩, ⟨456, true, (239991/1000000)⟩, ⟨378, true, (238823/1000000)⟩, ⟨368, true, (128139/1000000)⟩, ⟨268, true, (1463/15625)⟩, ⟨689, false, (303653/500000)⟩, ⟨269, true, (72629/500000)⟩, ⟨679, true, (100719/1000000)⟩, ⟨16, true, (157477/1000000)⟩, ⟨267, true, (1259/12500)⟩, ⟨247, true, (77187/200000)⟩, ⟨478, true, (10749/100000)⟩, ⟨567, true, (27869/250000)⟩, ⟨468, true, (10749/100000)⟩, ⟨135, false, (417719/500000)⟩, ⟨134, false, (136279/200000)⟩, ⟨589, true, (123969/1000000)⟩, ⟨189, true, (18843/62500)⟩, ⟨34, true, (168389/500000)⟩, ⟨24, true, (74477/250000)⟩, ⟨257, true, (82/625)⟩, ⟨369, true, (131187/1000000)⟩, ⟨129, true, (121483/1000000)⟩, ⟨489, true, (110877/1000000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨148, false, (474113653529/1100000000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 33, 34, 39, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 39, [13, 11], ⟨289, true, (708289/1000000)⟩⟩, ⟨.polynomial 56, [74, 68, 9], ⟨28, true, (17477/62500)⟩⟩, ⟨.polynomial 40, [73, 14, 61], ⟨13, true, (343477/1000000)⟩⟩, ⟨.polynomial 41, [74, 70, 10], ⟨38, true, (314139/1000000)⟩⟩, ⟨.polynomial 42, [74, 8, 58], ⟨15, true, (343477/1000000)⟩⟩, ⟨.polynomial 43, [71, 15, 30], ⟨239, true, (73889/200000)⟩⟩, ⟨.polynomial 0, [70, 69, 11], ⟨245, true, (425991/1000000)⟩⟩, ⟨.polynomial 44, [31, 10, 60], ⟨259, true, (369457/1000000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (369457/1000000)⟩, ⟨245, true, (425991/1000000)⟩, ⟨239, true, (73889/200000)⟩, ⟨15, true, (343477/1000000)⟩, ⟨38, true, (314139/1000000)⟩, ⟨13, true, (343477/1000000)⟩, ⟨28, true, (17477/62500)⟩, ⟨289, true, (708289/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [14, 66, 59], ⟨389, true, (424823/1000000)⟩⟩, ⟨.polynomial 46, [10, 64, 63], ⟨145, true, (31861/100000)⟩⟩, ⟨.polynomial 47, [26, 63, 21], ⟨569, true, (61039/200000)⟩⟩, ⟨.polynomial 2, [85, 10, 9, 37, 49], ⟨29, true, (119679/1000000)⟩⟩, ⟨.polynomial 4, [76, 4, 12, 75, 53], ⟨269, true, (145261/1000000)⟩⟩, ⟨.polynomial 8, [75, 70, 74, 3, 44], ⟨345, true, (164563/1000000)⟩⟩, ⟨.polynomial 8, [76, 71, 75, 4, 50], ⟨148, true, (152153/1000000)⟩⟩, ⟨.polynomial 60, [12, 5, 10, 77, 33], ⟨14, true, (313561/1000000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (313561/1000000)⟩, ⟨148, true, (152153/1000000)⟩, ⟨345, true, (164563/1000000)⟩, ⟨269, true, (145261/1000000)⟩, ⟨29, true, (119679/1000000)⟩, ⟨569, true, (61039/200000)⟩, ⟨145, true, (31861/100000)⟩, ⟨389, true, (424823/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 11, [12, 73, 85, 77, 51], ⟨48, true, (16497/125000)⟩⟩, ⟨.polynomial 12, [82, 44, 16, 78, 50], ⟨248, true, (110409/1000000)⟩⟩, ⟨.polynomial 57, [0, 38, 17, 75, 57], ⟨489, true, (6931/62500)⟩⟩, ⟨.polynomial 48, [7, 40, 87, 18, 63], ⟨129, true, (121491/1000000)⟩⟩, ⟨.polynomial 14, [14, 71, 19, 78, 53], ⟨279, true, (145259/1000000)⟩⟩, ⟨.polynomial 50, [21, 72, 0, 2, 58], ⟨479, true, (23429/250000)⟩⟩, ⟨.polynomial 18, [82, 95, 17, 88, 19, 85, 72], ⟨126, true, (66969/500000)⟩⟩, ⟨.polynomial 19, [40, 11, 90, 23, 6, 10, 60], ⟨46, true, (55961/500000)⟩⟩]
def state46 : List Endpoint := [⟨46, true, (55961/500000)⟩, ⟨126, true, (66969/500000)⟩, ⟨479, true, (23429/250000)⟩, ⟨279, true, (145259/1000000)⟩, ⟨129, true, (121491/1000000)⟩, ⟨489, true, (6931/62500)⟩, ⟨248, true, (110409/1000000)⟩, ⟨48, true, (16497/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [79, 23, 39, 4, 9, 3, 64], ⟨178, true, (23099/200000)⟩⟩, ⟨.polynomial 51, [7, 50, 6, 91, 25, 32, 62], ⟨346, true, (1321/10000)⟩⟩, ⟨.polynomial 22, [47, 92, 25, 85, 6, 33, 64], ⟨369, true, (13123/100000)⟩⟩, ⟨.polynomial 52, [92, 5, 18, 41, 21, 42, 64], ⟨347, true, (121393/500000)⟩⟩, ⟨.polynomial 24, [51, 81, 28, 98, 16, 29, 75], ⟨257, true, (16401/125000)⟩⟩, ⟨.polynomial 25, [11, 82, 10, 0, 28, 30, 69], ⟨578, true, (2121/15625)⟩⟩, ⟨.polynomial 61, [52, 82, 14, 88, 27, 8, 49], ⟨79, true, (136001/1000000)⟩⟩, ⟨.polynomial 58, [103, 82, 101, 22, 33, 51, 75], ⟨357, true, (161097/1000000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (161097/1000000)⟩, ⟨79, true, (136001/1000000)⟩, ⟨578, true, (2121/15625)⟩, ⟨257, true, (16401/125000)⟩, ⟨347, true, (121393/500000)⟩, ⟨369, true, (13123/100000)⟩, ⟨346, true, (1321/10000)⟩, ⟨178, true, (23099/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [105, 8, 96], ⟨24, true, (148961/500000)⟩⟩, ⟨.polynomial 53, [104, 9, 7], ⟨34, true, (168511/500000)⟩⟩, ⟨.polynomial 30, [100, 21, 7], ⟨239, true, (369491/1000000)⟩⟩, ⟨.polynomial 32, [6, 14, 88], ⟨259, true, (369467/1000000)⟩⟩, ⟨.polynomial 54, [8, 94, 14], ⟨349, true, (214751/500000)⟩⟩, ⟨.polynomial 55, [92, 15, 89], ⟨149, true, (69929/250000)⟩⟩, ⟨.polynomial 35, [13, 90, 89], ⟨189, true, (60299/200000)⟩⟩, ⟨.polynomial 49, [28, 48], ⟨589, true, (24803/200000)⟩⟩]
def state48 : List Endpoint := [⟨589, true, (24803/200000)⟩, ⟨189, true, (60299/200000)⟩, ⟨149, true, (69929/250000)⟩, ⟨349, true, (214751/500000)⟩, ⟨259, true, (369467/1000000)⟩, ⟨239, true, (369491/1000000)⟩, ⟨34, true, (168511/500000)⟩, ⟨24, true, (148961/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨589, true, (24803/200000)⟩, ⟨189, true, (60299/200000)⟩, ⟨149, true, (69929/250000)⟩, ⟨349, true, (214751/500000)⟩, ⟨259, true, (369467/1000000)⟩, ⟨239, true, (369491/1000000)⟩, ⟨34, true, (168511/500000)⟩, ⟨24, true, (148961/500000)⟩, ⟨357, true, (161097/1000000)⟩, ⟨79, true, (136001/1000000)⟩, ⟨578, true, (2121/15625)⟩, ⟨257, true, (16401/125000)⟩, ⟨369, true, (13123/100000)⟩, ⟨178, true, (23099/200000)⟩, ⟨126, true, (66969/500000)⟩, ⟨479, true, (23429/250000)⟩, ⟨279, true, (145259/1000000)⟩, ⟨129, true, (121491/1000000)⟩, ⟨489, true, (6931/62500)⟩, ⟨248, true, (110409/1000000)⟩, ⟨48, true, (16497/125000)⟩, ⟨148, true, (152153/1000000)⟩, ⟨345, true, (164563/1000000)⟩, ⟨269, true, (145261/1000000)⟩, ⟨145, true, (31861/100000)⟩, ⟨389, true, (424823/1000000)⟩, ⟨245, true, (425991/1000000)⟩, ⟨15, true, (343477/1000000)⟩, ⟨13, true, (343477/1000000)⟩, ⟨289, true, (708289/1000000)⟩, ⟨249, true, (708289/1000000)⟩, ⟨457, true, (13261/100000)⟩, ⟨17, true, (157477/1000000)⟩, ⟨456, true, (239991/1000000)⟩, ⟨368, true, (128139/1000000)⟩, ⟨16, true, (157477/1000000)⟩, ⟨356, true, (19719/125000)⟩, ⟨189, false, (364157802473/687500000000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 33, 35, 37, 39, 40, 41, 44, 45, 47, 52, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [24], ⟨134, false, (68139/100000)⟩⟩, ⟨.polynomial 37, [23], ⟨135, false, (835437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 68, 37, 80, 22, 70, 23], ⟨468, true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [58, 37, 77, 81, 80, 11, 13], ⟨567, true, (55759/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 65, 36, 81, 24, 68, 25], ⟨478, true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 65, 14, 82, 12, 31, 35], ⟨247, true, (193113/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 66, 15, 83, 86, 76, 29], ⟨267, true, (100721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [57, 43, 77, 80, 88, 35, 34], ⟨16, true, (157489/1000000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (157489/1000000)⟩, ⟨267, true, (100721/1000000)⟩, ⟨247, true, (193113/500000)⟩, ⟨478, true, (53749/500000)⟩, ⟨567, true, (55759/500000)⟩, ⟨468, true, (53749/500000)⟩, ⟨135, false, (835437/1000000)⟩, ⟨134, false, (68139/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 74, 22, 81, 38, 11, 10], ⟨469, true, (374913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 75, 23, 82, 25, 74, 68], ⟨679, true, (100721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 76, 24, 83, 39, 35, 11], ⟨689, true, (96961/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [59, 44, 81, 82, 41, 15], ⟨269, true, (72631/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [60, 45, 82, 83, 56, 30, 12], ⟨689, false, (607297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [60, 4, 1, 84, 32, 42], ⟨268, true, (18727/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [61, 5, 2, 85, 86, 82, 39], ⟨368, true, (128277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 30, 31, 9, 87, 83, 40], ⟨378, true, (119753/500000)⟩⟩]
def state50 : List Endpoint := [⟨378, true, (119753/500000)⟩, ⟨368, true, (128277/1000000)⟩, ⟨268, true, (18727/200000)⟩, ⟨689, false, (607297/1000000)⟩, ⟨269, true, (72631/500000)⟩, ⟨689, true, (96961/250000)⟩, ⟨679, true, (100721/1000000)⟩, ⟨469, true, (374913/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [60, 5, 4, 2, 42, 80, 79], ⟨456, true, (120319/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 77, 82, 25, 45, 44, 92], ⟨17, true, (157489/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [58, 76, 83, 2, 23, 47], ⟨279, true, (72633/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 80, 81, 50, 25, 98, 47], ⟨37, true, (185743/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [57, 78, 79, 33, 44, 84, 83], ⟨457, true, (132611/1000000)⟩⟩, ⟨.polynomial 38, [14, 11], ⟨249, true, (177073/250000)⟩⟩, ⟨.polynomial 39, [15, 12], ⟨289, true, (177073/250000)⟩⟩, ⟨.polynomial 56, [103, 97, 9], ⟨28, true, (55927/200000)⟩⟩]
def state51 : List Endpoint := [⟨28, true, (55927/200000)⟩, ⟨289, true, (177073/250000)⟩, ⟨249, true, (177073/250000)⟩, ⟨457, true, (132611/1000000)⟩, ⟨37, true, (185743/500000)⟩, ⟨279, true, (72633/500000)⟩, ⟨17, true, (157489/1000000)⟩, ⟨456, true, (120319/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨28, true, (55927/200000)⟩, ⟨289, true, (177073/250000)⟩, ⟨249, true, (177073/250000)⟩, ⟨457, true, (132611/1000000)⟩, ⟨37, true, (185743/500000)⟩, ⟨279, true, (72633/500000)⟩, ⟨17, true, (157489/1000000)⟩, ⟨456, true, (120319/500000)⟩, ⟨378, true, (119753/500000)⟩, ⟨368, true, (128277/1000000)⟩, ⟨689, false, (607297/1000000)⟩, ⟨269, true, (72631/500000)⟩, ⟨679, true, (100721/1000000)⟩, ⟨16, true, (157489/1000000)⟩, ⟨247, true, (193113/500000)⟩, ⟨478, true, (53749/500000)⟩, ⟨567, true, (55759/500000)⟩, ⟨468, true, (53749/500000)⟩, ⟨135, false, (835437/1000000)⟩, ⟨134, false, (68139/100000)⟩, ⟨589, true, (24803/200000)⟩, ⟨189, true, (60299/200000)⟩, ⟨34, true, (168511/500000)⟩, ⟨24, true, (148961/500000)⟩, ⟨257, true, (16401/125000)⟩, ⟨369, true, (13123/100000)⟩, ⟨129, true, (121491/1000000)⟩, ⟨489, true, (6931/62500)⟩, ⟨248, true, (110409/1000000)⟩, ⟨356, true, (19719/125000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨345, false, (7283819389/15625000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 35, 36, 41, 42, 43, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 40, [70, 13, 58], ⟨13, true, (343489/1000000)⟩⟩, ⟨.polynomial 41, [71, 67, 10], ⟨38, true, (314277/1000000)⟩⟩, ⟨.polynomial 42, [71, 8, 55], ⟨15, true, (343489/1000000)⟩⟩, ⟨.polynomial 43, [68, 14, 28], ⟨239, true, (92373/250000)⟩⟩, ⟨.polynomial 0, [67, 66, 11], ⟨245, true, (213319/500000)⟩⟩, ⟨.polynomial 44, [29, 10, 57], ⟨259, true, (184737/500000)⟩⟩, ⟨.polynomial 45, [14, 63, 56], ⟨389, true, (212753/500000)⟩⟩, ⟨.polynomial 46, [10, 61, 60], ⟨145, true, (318611/1000000)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (318611/1000000)⟩, ⟨389, true, (212753/500000)⟩, ⟨259, true, (184737/500000)⟩, ⟨245, true, (213319/500000)⟩, ⟨239, true, (92373/250000)⟩, ⟨15, true, (343489/1000000)⟩, ⟨38, true, (314277/1000000)⟩, ⟨13, true, (343489/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [24, 60, 20], ⟨569, true, (305239/1000000)⟩⟩, ⟨.polynomial 2, [82, 10, 9, 35, 46], ⟨29, true, (119683/1000000)⟩⟩, ⟨.polynomial 4, [73, 4, 12, 72, 50], ⟨269, true, (9079/62500)⟩⟩, ⟨.polynomial 62, [74, 12, 39, 0, 50], ⟨268, true, (23409/250000)⟩⟩, ⟨.polynomial 8, [73, 68, 72, 4, 47], ⟨148, true, (76077/500000)⟩⟩, ⟨.polynomial 60, [12, 5, 10, 74, 31], ⟨14, true, (313573/1000000)⟩⟩, ⟨.polynomial 11, [12, 70, 82, 74, 48], ⟨48, true, (33001/250000)⟩⟩, ⟨.polynomial 12, [79, 42, 16, 75, 47], ⟨248, true, (27603/250000)⟩⟩]
def state53 : List Endpoint := [⟨248, true, (27603/250000)⟩, ⟨48, true, (33001/250000)⟩, ⟨14, true, (313573/1000000)⟩, ⟨148, true, (76077/500000)⟩, ⟨268, true, (23409/250000)⟩, ⟨269, true, (9079/62500)⟩, ⟨29, true, (119683/1000000)⟩, ⟨569, true, (305239/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 57, [0, 36, 17, 72, 54], ⟨489, true, (13863/125000)⟩⟩, ⟨.polynomial 48, [7, 38, 84, 18, 60], ⟨129, true, (60747/500000)⟩⟩, ⟨.polynomial 50, [20, 68, 23, 1, 54], ⟨479, true, (46859/500000)⟩⟩, ⟨.polynomial 18, [78, 91, 16, 84, 18, 81, 68], ⟨126, true, (6697/50000)⟩⟩, ⟨.polynomial 19, [37, 10, 86, 22, 5, 9, 56], ⟨46, true, (111929/1000000)⟩⟩, ⟨.polynomial 20, [75, 22, 36, 3, 8, 26, 60], ⟨178, true, (57749/500000)⟩⟩, ⟨.polynomial 51, [6, 47, 5, 87, 24, 31, 58], ⟨346, true, (132219/1000000)⟩⟩, ⟨.polynomial 22, [44, 88, 24, 81, 5, 32, 60], ⟨369, true, (131251/1000000)⟩⟩]
def state54 : List Endpoint := [⟨369, true, (131251/1000000)⟩, ⟨346, true, (132219/1000000)⟩, ⟨178, true, (57749/500000)⟩, ⟨46, true, (111929/1000000)⟩, ⟨126, true, (6697/50000)⟩, ⟨479, true, (46859/500000)⟩, ⟨129, true, (60747/500000)⟩, ⟨489, true, (13863/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [88, 5, 17, 38, 20, 39, 60], ⟨347, true, (121619/500000)⟩⟩, ⟨.polynomial 24, [48, 77, 27, 94, 15, 28, 71], ⟨257, true, (13121/100000)⟩⟩, ⟨.polynomial 25, [10, 78, 9, 0, 27, 29, 65], ⟨578, true, (135747/1000000)⟩⟩, ⟨.polynomial 61, [49, 78, 13, 84, 26, 8, 46], ⟨79, true, (3401/25000)⟩⟩, ⟨.polynomial 58, [99, 78, 97, 21, 32, 48, 71], ⟨357, true, (2519/15625)⟩⟩, ⟨.polynomial 27, [101, 8, 92], ⟨24, true, (297929/1000000)⟩⟩, ⟨.polynomial 63, [102, 96, 18], ⟨28, true, (69909/250000)⟩⟩, ⟨.polynomial 53, [101, 10, 8], ⟨34, true, (84287/250000)⟩⟩]
def state55 : List Endpoint := [⟨34, true, (84287/250000)⟩, ⟨28, true, (69909/250000)⟩, ⟨24, true, (297929/1000000)⟩, ⟨357, true, (2519/15625)⟩, ⟨79, true, (3401/25000)⟩, ⟨578, true, (135747/1000000)⟩, ⟨257, true, (13121/100000)⟩, ⟨347, true, (121619/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 30, [97, 21, 8], ⟨239, true, (73903/200000)⟩⟩, ⟨.polynomial 54, [8, 90, 14], ⟨349, true, (107489/250000)⟩⟩, ⟨.polynomial 55, [88, 15, 85], ⟨149, true, (139859/500000)⟩⟩, ⟨.polynomial 35, [13, 86, 85], ⟨189, true, (150749/500000)⟩⟩, ⟨.polynomial 49, [27, 46], ⟨589, true, (24807/200000)⟩⟩, ⟨.polynomial 59, [29], ⟨134, false, (681389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 96, 51, 108, 23, 98, 25], ⟨468, true, (107503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [86, 48, 105, 109, 108, 10, 12], ⟨567, true, (55769/500000)⟩⟩]
def state56 : List Endpoint := [⟨567, true, (55769/500000)⟩, ⟨468, true, (107503/1000000)⟩, ⟨134, false, (681389/1000000)⟩, ⟨589, true, (24807/200000)⟩, ⟨189, true, (150749/500000)⟩, ⟨149, true, (139859/500000)⟩, ⟨349, true, (107489/250000)⟩, ⟨239, true, (73903/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨567, true, (55769/500000)⟩, ⟨468, true, (107503/1000000)⟩, ⟨134, false, (681389/1000000)⟩, ⟨589, true, (24807/200000)⟩, ⟨189, true, (150749/500000)⟩, ⟨149, true, (139859/500000)⟩, ⟨349, true, (107489/250000)⟩, ⟨239, true, (73903/200000)⟩, ⟨34, true, (84287/250000)⟩, ⟨28, true, (69909/250000)⟩, ⟨24, true, (297929/1000000)⟩, ⟨357, true, (2519/15625)⟩, ⟨79, true, (3401/25000)⟩, ⟨257, true, (13121/100000)⟩, ⟨369, true, (131251/1000000)⟩, ⟨126, true, (6697/50000)⟩, ⟨479, true, (46859/500000)⟩, ⟨129, true, (60747/500000)⟩, ⟨489, true, (13863/125000)⟩, ⟨48, true, (33001/250000)⟩, ⟨148, true, (76077/500000)⟩, ⟨268, true, (23409/250000)⟩, ⟨269, true, (9079/62500)⟩, ⟨145, true, (318611/1000000)⟩, ⟨389, true, (212753/500000)⟩, ⟨245, true, (213319/500000)⟩, ⟨15, true, (343489/1000000)⟩, ⟨13, true, (343489/1000000)⟩, ⟨289, true, (177073/250000)⟩, ⟨249, true, (177073/250000)⟩, ⟨457, true, (132611/1000000)⟩, ⟨279, true, (72633/500000)⟩, ⟨17, true, (157489/1000000)⟩, ⟨456, true, (120319/500000)⟩, ⟨135, false, (835437/1000000)⟩, ⟨356, true, (19719/125000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨15, false, (78678476307/125000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨35, false, (105957/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66729378733/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 21, 22, 23, 25, 27, 28, 29, 32, 33, 35, 37, 39, 41, 42, 43, 45, 46, 47, 58, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 58, 32, 74, 19, 61, 20], ⟨478, true, (107503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [50, 58, 13, 75, 11, 26, 30], ⟨247, true, (193189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [51, 59, 14, 76, 79, 69, 24], ⟨267, true, (50361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 38, 70, 73, 81, 30, 29], ⟨16, true, (39373/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [50, 67, 19, 74, 33, 10, 9], ⟨469, true, (93753/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 68, 20, 75, 36, 67, 61], ⟨679, true, (50361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [52, 69, 21, 76, 34, 30, 10], ⟨689, true, (48499/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [52, 40, 74, 75, 48, 25, 10], ⟨689, false, (303647/500000)⟩⟩]
def state57 : List Endpoint := [⟨689, false, (303647/500000)⟩, ⟨689, true, (48499/125000)⟩, ⟨679, true, (50361/500000)⟩, ⟨469, true, (93753/250000)⟩, ⟨16, true, (39373/250000)⟩, ⟨267, true, (50361/500000)⟩, ⟨247, true, (193189/500000)⟩, ⟨478, true, (107503/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 3, 30, 76, 77, 73, 32], ⟨368, true, (2567/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 25, 40, 7, 78, 74, 33], ⟨378, true, (47973/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [51, 3, 32, 31, 35, 71, 70], ⟨456, true, (240981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 68, 73, 22, 38, 37, 83], ⟨17, true, (39373/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [50, 67, 74, 2, 19, 40], ⟨279, true, (145269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 71, 72, 43, 21, 89, 40], ⟨37, true, (92891/250000)⟩⟩, ⟨.polynomial 38, [11, 8], ⟨249, true, (354147/500000)⟩⟩, ⟨.polynomial 39, [12, 9], ⟨289, true, (354147/500000)⟩⟩]
def state58 : List Endpoint := [⟨289, true, (354147/500000)⟩, ⟨249, true, (354147/500000)⟩, ⟨37, true, (92891/250000)⟩, ⟨279, true, (145269/1000000)⟩, ⟨17, true, (39373/250000)⟩, ⟨456, true, (240981/1000000)⟩, ⟨378, true, (47973/200000)⟩, ⟨368, true, (2567/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 40, [91, 12, 79], ⟨13, true, (85873/250000)⟩⟩, ⟨.polynomial 41, [92, 88, 8], ⟨38, true, (6287/20000)⟩⟩, ⟨.polynomial 42, [92, 6, 76], ⟨15, true, (85873/250000)⟩⟩, ⟨.polynomial 0, [87, 86, 8], ⟨245, true, (426981/1000000)⟩⟩, ⟨.polynomial 44, [33, 7, 77], ⟨259, true, (369479/1000000)⟩⟩, ⟨.polynomial 45, [11, 83, 76], ⟨389, true, (85173/200000)⟩⟩, ⟨.polynomial 47, [22, 79, 16], ⟨569, true, (15263/50000)⟩⟩, ⟨.polynomial 2, [101, 7, 32, 40, 65], ⟨29, true, (29921/250000)⟩⟩]
def state59 : List Endpoint := [⟨29, true, (29921/250000)⟩, ⟨569, true, (15263/50000)⟩, ⟨389, true, (85173/200000)⟩, ⟨259, true, (369479/1000000)⟩, ⟨245, true, (426981/1000000)⟩, ⟨15, true, (85873/250000)⟩, ⟨38, true, (6287/20000)⟩, ⟨13, true, (85873/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 4, [92, 3, 9, 91, 69], ⟨269, true, (29053/200000)⟩⟩, ⟨.polynomial 60, [8, 48, 6, 91, 59], ⟨14, true, (12543/40000)⟩⟩, ⟨.polynomial 11, [8, 87, 99, 91, 66], ⟨48, true, (66009/500000)⟩⟩, ⟨.polynomial 12, [96, 45, 11, 92, 65], ⟨248, true, (110413/1000000)⟩⟩, ⟨.polynomial 57, [0, 31, 12, 89, 71], ⟨489, true, (27727/250000)⟩⟩, ⟨.polynomial 48, [5, 33, 101, 13, 77], ⟨129, true, (24299/200000)⟩⟩, ⟨.polynomial 50, [15, 85, 17, 1, 71], ⟨479, true, (93719/1000000)⟩⟩, ⟨.polynomial 18, [95, 108, 12, 101, 14, 98, 85], ⟨126, true, (133941/1000000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (133941/1000000)⟩, ⟨479, true, (93719/1000000)⟩, ⟨129, true, (24299/200000)⟩, ⟨489, true, (27727/250000)⟩, ⟨248, true, (110413/1000000)⟩, ⟨48, true, (66009/500000)⟩, ⟨14, true, (12543/40000)⟩, ⟨269, true, (29053/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨126, true, (133941/1000000)⟩, ⟨479, true, (93719/1000000)⟩, ⟨129, true, (24299/200000)⟩, ⟨489, true, (27727/250000)⟩, ⟨248, true, (110413/1000000)⟩, ⟨48, true, (66009/500000)⟩, ⟨14, true, (12543/40000)⟩, ⟨269, true, (29053/200000)⟩, ⟨29, true, (29921/250000)⟩, ⟨569, true, (15263/50000)⟩, ⟨389, true, (85173/200000)⟩, ⟨245, true, (426981/1000000)⟩, ⟨15, true, (85873/250000)⟩, ⟨13, true, (85873/250000)⟩, ⟨289, true, (354147/500000)⟩, ⟨249, true, (354147/500000)⟩, ⟨37, true, (92891/250000)⟩, ⟨279, true, (145269/1000000)⟩, ⟨368, true, (2567/20000)⟩, ⟨689, false, (303647/500000)⟩, ⟨16, true, (39373/250000)⟩, ⟨267, true, (50361/500000)⟩, ⟨247, true, (193189/500000)⟩, ⟨478, true, (107503/1000000)⟩, ⟨468, true, (107503/1000000)⟩, ⟨134, false, (681389/1000000)⟩, ⟨589, true, (24807/200000)⟩, ⟨189, true, (150749/500000)⟩, ⟨239, true, (73903/200000)⟩, ⟨34, true, (84287/250000)⟩, ⟨24, true, (297929/1000000)⟩, ⟨369, true, (131251/1000000)⟩, ⟨148, true, (76077/500000)⟩, ⟨145, true, (318611/1000000)⟩, ⟨457, true, (132611/1000000)⟩, ⟨135, false, (835437/1000000)⟩, ⟨356, true, (19719/125000)⟩, ⟨158, false, (405597747761/687500000000)⟩, ⟨145, false, (13898384287/25000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (722421/1000000)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨235, false, (722421/1000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨49, false, (166829337573/200000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨13, false, (78678476307/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 23, 24, 28, 29, 30, 31, 33, 34, 35, 36, 39, 40, 42, 46, 52, 55, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 19, [24, 8, 68, 15, 5, 7, 42], ⟨46, true, (111933/1000000)⟩⟩, ⟨.polynomial 20, [58, 15, 24, 3, 33, 18, 46], ⟨178, true, (231/2000)⟩⟩, ⟨.polynomial 51, [6, 33, 5, 69, 17, 20, 44], ⟨346, true, (66141/500000)⟩⟩, ⟨.polynomial 22, [30, 70, 17, 64, 5, 21, 46], ⟨369, true, (131263/1000000)⟩⟩, ⟨.polynomial 52, [70, 5, 14, 26, 32, 27, 46], ⟨347, true, (60869/250000)⟩⟩, ⟨.polynomial 24, [35, 60, 20, 76, 13, 39, 55], ⟨257, true, (32803/250000)⟩⟩, ⟨.polynomial 25, [10, 61, 9, 0, 20, 40, 51], ⟨578, true, (33937/250000)⟩⟩, ⟨.polynomial 61, [36, 61, 13, 67, 20, 8, 32], ⟨79, true, (68029/500000)⟩⟩]
def state61 : List Endpoint := [⟨79, true, (68029/500000)⟩, ⟨578, true, (33937/250000)⟩, ⟨257, true, (32803/250000)⟩, ⟨347, true, (60869/250000)⟩, ⟨369, true, (131263/1000000)⟩, ⟨346, true, (66141/500000)⟩, ⟨178, true, (231/2000)⟩, ⟨46, true, (111933/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 58, [81, 61, 79, 18, 24, 34, 56], ⟨357, true, (40319/250000)⟩⟩, ⟨.polynomial 27, [83, 8, 74], ⟨24, true, (297933/1000000)⟩⟩, ⟨.polynomial 53, [82, 9, 7], ⟨34, true, (67443/200000)⟩⟩, ⟨.polynomial 64, [78, 11, 72], ⟨123, true, (319941/1000000)⟩⟩, ⟨.polynomial 30, [79, 19, 8], ⟨239, true, (46191/125000)⟩⟩, ⟨.polynomial 54, [8, 73, 14], ⟨349, true, (86039/200000)⟩⟩, ⟨.polynomial 55, [71, 15, 68], ⟨149, true, (279719/1000000)⟩⟩, ⟨.polynomial 35, [13, 69, 68], ⟨189, true, (603/2000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (603/2000)⟩, ⟨149, true, (279719/1000000)⟩, ⟨349, true, (86039/200000)⟩, ⟨239, true, (46191/125000)⟩, ⟨123, true, (319941/1000000)⟩, ⟨34, true, (67443/200000)⟩, ⟨24, true, (297933/1000000)⟩, ⟨357, true, (40319/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [25, 35], ⟨589, true, (24809/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 78, 37, 89, 22, 79, 49], ⟨468, true, (21501/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 73, 10, 89, 8, 29, 33], ⟨247, true, (386459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [66, 55, 83, 86, 94, 32, 31], ⟨16, true, (157493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 81, 20, 87, 35, 6, 5], ⟨469, true, (46883/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 82, 21, 88, 35, 31, 5], ⟨689, true, (38807/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 1, 29, 87, 26, 36], ⟨268, true, (93637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 2, 30, 88, 89, 85, 33], ⟨368, true, (32097/250000)⟩⟩]
def state63 : List Endpoint := [⟨368, true, (32097/250000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨689, true, (38807/100000)⟩, ⟨469, true, (46883/125000)⟩, ⟨16, true, (157493/1000000)⟩, ⟨247, true, (386459/1000000)⟩, ⟨468, true, (21501/200000)⟩, ⟨589, true, (24809/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 25, 41, 5, 90, 86, 34], ⟨378, true, (48011/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 3, 32, 2, 36, 84, 83], ⟨456, true, (241163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 81, 86, 17, 39, 38, 95], ⟨17, true, (157493/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 80, 87, 2, 14, 41], ⟨279, true, (145271/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 84, 85, 62, 17, 101, 41], ⟨37, true, (92901/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 27, 22, 85, 65, 90, 5], ⟨367, true, (22251/200000)⟩⟩, ⟨.polynomial 56, [104, 98, 7], ⟨28, true, (279637/1000000)⟩⟩, ⟨.polynomial 40, [103, 11, 92], ⟨13, true, (343493/1000000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (343493/1000000)⟩, ⟨28, true, (279637/1000000)⟩, ⟨367, true, (22251/200000)⟩, ⟨37, true, (92901/250000)⟩, ⟨279, true, (145271/1000000)⟩, ⟨17, true, (157493/1000000)⟩, ⟨456, true, (241163/1000000)⟩, ⟨378, true, (48011/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨13, true, (343493/1000000)⟩, ⟨28, true, (279637/1000000)⟩, ⟨367, true, (22251/200000)⟩, ⟨37, true, (92901/250000)⟩, ⟨279, true, (145271/1000000)⟩, ⟨17, true, (157493/1000000)⟩, ⟨456, true, (241163/1000000)⟩, ⟨378, true, (48011/200000)⟩, ⟨368, true, (32097/250000)⟩, ⟨468, true, (21501/200000)⟩, ⟨589, true, (24809/200000)⟩, ⟨189, true, (603/2000)⟩, ⟨123, true, (319941/1000000)⟩, ⟨34, true, (67443/200000)⟩, ⟨257, true, (32803/250000)⟩, ⟨126, true, (133941/1000000)⟩, ⟨129, true, (24299/200000)⟩, ⟨489, true, (27727/250000)⟩, ⟨269, true, (29053/200000)⟩, ⟨289, true, (354147/500000)⟩, ⟨249, true, (354147/500000)⟩, ⟨267, true, (50361/500000)⟩, ⟨134, false, (681389/1000000)⟩, ⟨145, true, (318611/1000000)⟩, ⟨457, true, (132611/1000000)⟩, ⟨135, false, (835437/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (3204867907/6875000000)⟩, ⟨289, false, (174953/200000)⟩, ⟨128, false, (166847373251/200000000000)⟩, ⟨258, false, (3945736388343/5500000000000)⟩, ⟨249, false, (174953/200000)⟩, ⟨123, false, (629421577407/1000000000000)⟩, ⟨89, false, (16783472643/20000000000)⟩, ⟨59, false, (157358464641/250000000000)⟩, ⟨38, false, (153077634521/275000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (11101615713/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (477666218193/1375000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (13345959743/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 20, 21, 26, 32, 34, 35, 39, 46, 47, 53, 57, 65, 66, 67, 71, 73, 74, 75, 76, 77, 78, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [54, 50, 8], ⟨38, true, (78597/250000)⟩⟩, ⟨.polynomial 42, [54, 6, 40], ⟨15, true, (343493/1000000)⟩⟩, ⟨.polynomial 65, [51, 23, 4], ⟨237, true, (304977/1000000)⟩⟩, ⟨.polynomial 0, [50, 49, 9], ⟨245, true, (427163/1000000)⟩⟩, ⟨.polynomial 45, [11, 46, 40], ⟨389, true, (85211/200000)⟩⟩, ⟨.polynomial 2, [62, 24, 6, 21, 34], ⟨29, true, (23937/200000)⟩⟩, ⟨.polynomial 60, [6, 29, 4, 51, 31], ⟨14, true, (39197/125000)⟩⟩, ⟨.polynomial 11, [6, 48, 59, 51, 34], ⟨48, true, (66013/500000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (66013/500000)⟩, ⟨14, true, (39197/125000)⟩, ⟨29, true, (23937/200000)⟩, ⟨389, true, (85211/200000)⟩, ⟨245, true, (427163/1000000)⟩, ⟨237, true, (304977/1000000)⟩, ⟨15, true, (343493/1000000)⟩, ⟨38, true, (78597/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 12, [56, 25, 27, 52, 34], ⟨248, true, (55207/500000)⟩⟩, ⟨.polynomial 57, [0, 19, 28, 50, 39], ⟨489, true, (11091/100000)⟩⟩, ⟨.polynomial 48, [4, 21, 61, 29, 43], ⟨129, true, (15187/125000)⟩⟩, ⟨.polynomial 50, [31, 47, 15, 1, 39], ⟨479, true, (2343/25000)⟩⟩, ⟨.polynomial 19, [21, 6, 62, 32, 4, 30, 40], ⟨46, true, (22387/200000)⟩⟩, ⟨.polynomial 22, [24, 62, 32, 56, 2, 21, 42], ⟨369, true, (131269/1000000)⟩⟩, ⟨.polynomial 25, [5, 52, 4, 28, 33, 38, 45], ⟨578, true, (135749/1000000)⟩⟩, ⟨.polynomial 61, [28, 52, 8, 57, 15, 3, 37], ⟨79, true, (34017/250000)⟩⟩]
def state66 : List Endpoint := [⟨79, true, (34017/250000)⟩, ⟨578, true, (135749/1000000)⟩, ⟨369, true, (131269/1000000)⟩, ⟨46, true, (22387/200000)⟩, ⟨479, true, (2343/25000)⟩, ⟨129, true, (15187/125000)⟩, ⟨489, true, (11091/100000)⟩, ⟨248, true, (55207/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 58, [71, 52, 69, 11, 19, 26, 49], ⟨357, true, (40327/250000)⟩⟩, ⟨.polynomial 27, [73, 4, 64], ⟨24, true, (59587/200000)⟩⟩, ⟨.polynomial 66, [71, 2, 56], ⟨59, true, (80517/250000)⟩⟩, ⟨.polynomial 30, [68, 37, 5], ⟨239, true, (184767/500000)⟩⟩, ⟨.polynomial 55, [60, 8, 57], ⟨149, true, (6993/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [56, 29, 71, 75, 74, 4, 6], ⟨567, true, (55777/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [56, 60, 6, 75, 4, 18, 42], ⟨247, true, (193251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 66, 38, 72, 27, 65, 60], ⟨679, true, (100723/1000000)⟩⟩]
def state67 : List Endpoint := [⟨679, true, (100723/1000000)⟩, ⟨247, true, (193251/500000)⟩, ⟨567, true, (55777/500000)⟩, ⟨149, true, (6993/25000)⟩, ⟨239, true, (184767/500000)⟩, ⟨59, true, (80517/250000)⟩, ⟨24, true, (59587/200000)⟩, ⟨357, true, (40327/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨679, true, (100723/1000000)⟩, ⟨247, true, (193251/500000)⟩, ⟨567, true, (55777/500000)⟩, ⟨149, true, (6993/25000)⟩, ⟨239, true, (184767/500000)⟩, ⟨59, true, (80517/250000)⟩, ⟨479, true, (2343/25000)⟩, ⟨48, true, (66013/500000)⟩, ⟨389, true, (85211/200000)⟩, ⟨237, true, (304977/1000000)⟩, ⟨13, true, (343493/1000000)⟩, ⟨279, true, (145271/1000000)⟩, ⟨123, true, (319941/1000000)⟩, ⟨289, true, (354147/500000)⟩, ⟨249, true, (354147/500000)⟩, ⟨134, false, (681389/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨249, false, (174953/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 12, 16, 19, 21, 24, 28, 36, 43, 44, 46, 50, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 77, 78, 81, 82] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [17, 6, 11, 1, 28, 26, 8], ⟨378, true, (48031/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [17, 19, 25, 0, 5, 14], ⟨279, true, (18159/125000)⟩⟩]
def state68 : List Endpoint := [⟨279, true, (18159/125000)⟩, ⟨378, true, (48031/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-66013/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-80517/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-184767/500000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-354147/500000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-354147/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((681389/1000000),[])]
def factor10 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-6993/25000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-304977/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-18159/125000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-343493/1000000),[])]
def factor33 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-319941/1000000),[])]
def factor34 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-55777/500000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-100723/1000000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (66013/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((66013/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (80517/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((80517/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨239, true, (184767/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((184767/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (354147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((354147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (354147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((354147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (681389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((681389/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (6993/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((6993/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (304977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((304977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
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
  · have he := hb (⟨279, true, (18159/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((18159/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation31.terms (by simpa [CoordinateRelation31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨13, true, (343493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((343493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (319941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((319941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (55777/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((55777/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (100723/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((100723/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((79093/500000),(20067/62500)), ((37799/250000),(297081/1000000)), ((622973/1000000),(711827/1000000)), ((622973/1000000),(707839/1000000)), ((622973/1000000),(711827/1000000)), ((66437/100000),(773279/1000000)), ((163071/500000),(112173/250000)), ((187901/1000000),(154931/500000)), ((37859/125000),(58347/125000)), ((144801/200000),(409593/500000)), ((94047/100000),1), ((2118143/5500000),(469983/1000000)), ((37799/250000),(67363/200000)), ((11423/12500),1)]

def box0 : Box := [((128733/1000000),(90257/200000)), ((62623/500000),(239061/500000)), ((266921/500000),(105957/125000)), ((258571/500000),(100639/125000)), ((266917/500000),(105957/125000)), ((68589/125000),(871267/1000000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((41677/50000),1), ((2118143/5500000),(31657/55000)), ((62623/500000),(239001/500000)), ((404853/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(128733/1000000)⟩, ⟨1,1,true,(62623/500000)⟩, ⟨2,3,true,(258571/500000)⟩, ⟨3,12,false,(239001/500000)⟩, ⟨4,12,true,(62623/500000)⟩, ⟨5,1,false,(239061/500000)⟩, ⟨6,10,true,(41677/50000)⟩, ⟨6,13,true,(404853/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128733/1000000),(90257/200000)), ((62623/500000),(239061/500000)), ((266921/500000),(778569/1000000)), ((29231/50000),(159449/200000)), ((266917/500000),(16743/20000)), ((68589/125000),(165999/200000)), ((67707/250000),(38483/62500)), ((32181/250000),(108711/250000)), ((135203/500000),(19243/31250)), ((565627/1000000),(217821/250000)), ((174467/200000),1), ((2118143/5500000),(31657/55000)), ((62623/500000),(447131/1000000)), ((832929/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(447131/1000000)⟩, ⟨8,2,false,(778569/1000000)⟩, ⟨8,3,true,(29231/50000)⟩, ⟨8,10,true,(174467/200000)⟩, ⟨9,3,false,(159449/200000)⟩, ⟨10,4,false,(16743/20000)⟩, ⟨11,5,false,(165999/200000)⟩, ⟨11,13,true,(832929/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128733/1000000),(90257/200000)), ((62623/500000),(214269/500000)), ((266921/500000),(778569/1000000)), ((29231/50000),(159449/200000)), ((266917/500000),(16743/20000)), ((68589/125000),(165999/200000)), ((67707/250000),(532991/1000000)), ((142349/1000000),(421829/1000000)), ((135259/500000),(60489/100000)), ((26057/40000),(173873/200000)), ((174467/200000),1), ((2118143/5500000),(31657/55000)), ((62623/500000),(447131/1000000)), ((832929/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(142349/1000000)⟩, ⟨13,6,false,(532991/1000000)⟩, ⟨13,7,false,(421829/1000000)⟩, ⟨14,1,false,(214269/500000)⟩, ⟨15,9,false,(173873/200000)⟩, ⟨16,8,true,(135259/500000)⟩, ⟨17,9,true,(26057/40000)⟩, ⟨18,8,false,(60489/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((142349/1000000),(90257/200000)), ((62623/500000),(422109/1000000)), ((266921/500000),(774343/1000000)), ((29231/50000),(159449/200000)), ((266917/500000),(774343/1000000)), ((29231/50000),(165999/200000)), ((141821/500000),(532991/1000000)), ((32011/200000),(421829/1000000)), ((135259/500000),(60489/100000)), ((26057/40000),(173873/200000)), ((174467/200000),1), ((2118143/5500000),(31657/55000)), ((62623/500000),(447131/1000000)), ((832929/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,true,(32011/200000)⟩, ⟨20,1,false,(422109/1000000)⟩, ⟨20,6,true,(141821/500000)⟩, ⟨21,5,true,(29231/50000)⟩, ⟨22,4,false,(778569/1000000)⟩, ⟨23,0,true,(142349/1000000)⟩, ⟨24,2,false,(774343/1000000)⟩, ⟨25,4,false,(774343/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((142349/1000000),(195231/500000)), ((33811/250000),(422109/1000000)), ((29231/50000),(774343/1000000)), ((29231/50000),(774343/1000000)), ((29231/50000),(774343/1000000)), ((151177/250000),(165999/200000)), ((141821/500000),(532991/1000000)), ((32011/200000),(421829/1000000)), ((135259/500000),(60489/100000)), ((26057/40000),(173873/200000)), ((174467/200000),1), ((2118143/5500000),(31657/55000)), ((33811/250000),(447131/1000000)), ((832929/1000000),1)]
def cutGroup4 : List Cut := [⟨26,12,true,(33811/250000)⟩, ⟨27,1,true,(33811/250000)⟩, ⟨28,3,false,(774343/1000000)⟩, ⟨28,4,true,(29231/50000)⟩, ⟨29,2,true,(282081/500000)⟩, ⟨29,5,true,(151177/250000)⟩, ⟨30,0,false,(195231/500000)⟩, ⟨31,2,true,(29231/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((145517/1000000),(386403/1000000)), ((135869/1000000),(38887/100000)), ((29231/50000),(152213/200000)), ((29231/50000),(774343/1000000)), ((29231/50000),(774343/1000000)), ((151177/250000),(165999/200000)), ((141821/500000),(532991/1000000)), ((32011/200000),(421829/1000000)), ((135259/500000),(60489/100000)), ((26057/40000),(173873/200000)), ((174467/200000),1), ((2118143/5500000),(31657/55000)), ((135869/1000000),(99357/250000)), ((832929/1000000),1)]
def cutGroup5 : List Cut := [⟨0,0,true,(145517/1000000)⟩, ⟨1,1,true,(135869/1000000)⟩, ⟨32,0,false,(386403/1000000)⟩, ⟨3,12,false,(99357/250000)⟩, ⟨4,12,true,(135869/1000000)⟩, ⟨5,1,false,(404809/1000000)⟩, ⟨33,1,false,(38887/100000)⟩, ⟨8,2,false,(152213/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((145517/1000000),(386403/1000000)), ((135869/1000000),(38887/100000)), ((29231/50000),(152213/200000)), ((38063/62500),(11498/15625)), ((29231/50000),(774343/1000000)), ((151177/250000),(79367/100000)), ((141821/500000),(490409/1000000)), ((32011/200000),(1174/3125)), ((135259/500000),(60489/100000)), ((26057/40000),(173873/200000)), ((911309/1000000),1), ((2118143/5500000),(137613/250000)), ((135869/1000000),(99357/250000)), ((221253/250000),1)]
def cutGroup6 : List Cut := [⟨8,3,true,(38063/62500)⟩, ⟨8,10,true,(911309/1000000)⟩, ⟨8,11,false,(137613/250000)⟩, ⟨9,3,false,(11498/15625)⟩, ⟨11,5,false,(79367/100000)⟩, ⟨11,13,true,(221253/250000)⟩, ⟨13,6,false,(490409/1000000)⟩, ⟨13,7,false,(1174/3125)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((145517/1000000),(386403/1000000)), ((135869/1000000),(357987/1000000)), ((29231/50000),(152213/200000)), ((38063/62500),(11498/15625)), ((29231/50000),(774343/1000000)), ((151177/250000),(79367/100000)), ((141821/500000),(490409/1000000)), ((173947/1000000),(74771/200000)), ((281141/1000000),(133377/250000)), ((174729/250000),(854341/1000000)), ((911309/1000000),1), ((2118143/5500000),(137613/250000)), ((135869/1000000),(99357/250000)), ((221253/250000),1)]
def cutGroup7 : List Cut := [⟨15,9,false,(854341/1000000)⟩, ⟨16,8,true,(281141/1000000)⟩, ⟨34,8,false,(296147/500000)⟩, ⟨17,9,true,(174729/250000)⟩, ⟨18,8,false,(133377/250000)⟩, ⟨19,7,true,(173947/1000000)⟩, ⟨35,7,false,(74771/200000)⟩, ⟨20,1,false,(357987/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((148753/1000000),(386403/1000000)), ((135869/1000000),(357987/1000000)), ((29231/50000),(367429/500000)), ((38063/62500),(11498/15625)), ((29231/50000),(367429/500000)), ((38063/62500),(79367/100000)), ((306927/1000000),(490409/1000000)), ((173947/1000000),(74771/200000)), ((281141/1000000),(133377/250000)), ((174729/250000),(854341/1000000)), ((911309/1000000),1), ((2118143/5500000),(511981/1000000)), ((36051/250000),(99357/250000)), ((221253/250000),1)]
def cutGroup8 : List Cut := [⟨20,6,true,(306927/1000000)⟩, ⟨21,5,true,(38063/62500)⟩, ⟨22,4,false,(152213/200000)⟩, ⟨23,0,true,(148753/1000000)⟩, ⟨24,2,false,(367429/500000)⟩, ⟨24,11,false,(511981/1000000)⟩, ⟨25,4,false,(367429/500000)⟩, ⟨26,12,true,(36051/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((39363/250000),(348509/1000000)), ((36051/250000),(357987/1000000)), ((38063/62500),(367429/500000)), ((38063/62500),(367429/500000)), ((38063/62500),(367429/500000)), ((10003/15625),(79367/100000)), ((306927/1000000),(490409/1000000)), ((173947/1000000),(74771/200000)), ((281141/1000000),(133377/250000)), ((174729/250000),(854341/1000000)), ((911309/1000000),1), ((2118143/5500000),(511981/1000000)), ((36051/250000),(99357/250000)), ((221253/250000),1)]
def cutGroup9 : List Cut := [⟨27,1,true,(36051/250000)⟩, ⟨28,3,false,(367429/500000)⟩, ⟨28,4,true,(38063/62500)⟩, ⟨29,2,true,(592753/1000000)⟩, ⟨29,5,true,(10003/15625)⟩, ⟨30,0,false,(348509/1000000)⟩, ⟨31,2,true,(38063/62500)⟩, ⟨0,0,true,(39363/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((39363/250000),(326243/1000000)), ((2284/15625),(331743/1000000)), ((38063/62500),(73409/100000)), ((622973/1000000),(367429/500000)), ((38063/62500),(367429/500000)), ((10003/15625),(79367/100000)), ((306927/1000000),(490409/1000000)), ((173947/1000000),(74771/200000)), ((281141/1000000),(133377/250000)), ((174729/250000),(854341/1000000)), ((94047/100000),1), ((2118143/5500000),(511981/1000000)), ((2284/15625),(88151/250000)), ((221253/250000),1)]
def cutGroup10 : List Cut := [⟨1,1,true,(2284/15625)⟩, ⟨32,0,false,(326243/1000000)⟩, ⟨3,12,false,(88151/250000)⟩, ⟨4,12,true,(2284/15625)⟩, ⟨33,1,false,(331743/1000000)⟩, ⟨8,2,false,(73409/100000)⟩, ⟨8,3,true,(622973/1000000)⟩, ⟨8,10,true,(94047/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((39363/250000),(326243/1000000)), ((2284/15625),(331743/1000000)), ((38063/62500),(73409/100000)), ((622973/1000000),(707839/1000000)), ((38063/62500),(367429/500000)), ((10003/15625),(773279/1000000)), ((306927/1000000),(112173/250000)), ((173947/1000000),(4041/12500)), ((35291/125000),(133377/250000)), ((174729/250000),(42101/50000)), ((94047/100000),1), ((2118143/5500000),(248501/500000)), ((2284/15625),(88151/250000)), ((11423/12500),1)]
def cutGroup11 : List Cut := [⟨8,11,false,(248501/500000)⟩, ⟨9,3,false,(707839/1000000)⟩, ⟨11,5,false,(773279/1000000)⟩, ⟨11,13,true,(11423/12500)⟩, ⟨13,6,false,(112173/250000)⟩, ⟨13,7,false,(4041/12500)⟩, ⟨15,9,false,(42101/50000)⟩, ⟨36,8,true,(35291/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((39363/250000),(326243/1000000)), ((2284/15625),(297081/1000000)), ((38063/62500),(73409/100000)), ((622973/1000000),(707839/1000000)), ((38063/62500),(367429/500000)), ((10003/15625),(773279/1000000)), ((306927/1000000),(112173/250000)), ((187901/1000000),(154931/500000)), ((37859/125000),(58347/125000)), ((144801/200000),(409593/500000)), ((94047/100000),1), ((2118143/5500000),(248501/500000)), ((2284/15625),(88151/250000)), ((11423/12500),1)]
def cutGroup12 : List Cut := [⟨37,9,false,(409593/500000)⟩, ⟨16,8,true,(36431/125000)⟩, ⟨38,8,true,(37859/125000)⟩, ⟨17,9,true,(144801/200000)⟩, ⟨18,8,false,(58347/125000)⟩, ⟨19,7,true,(187901/1000000)⟩, ⟨35,7,false,(154931/500000)⟩, ⟨20,1,false,(297081/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((79093/500000),(326243/1000000)), ((2284/15625),(297081/1000000)), ((38063/62500),(711827/1000000)), ((622973/1000000),(707839/1000000)), ((38063/62500),(711827/1000000)), ((10003/15625),(773279/1000000)), ((163071/500000),(112173/250000)), ((187901/1000000),(154931/500000)), ((37859/125000),(58347/125000)), ((144801/200000),(409593/500000)), ((94047/100000),1), ((2118143/5500000),(469983/1000000)), ((37799/250000),(67363/200000)), ((11423/12500),1)]
def cutGroup13 : List Cut := [⟨20,6,true,(163071/500000)⟩, ⟨39,12,false,(67363/200000)⟩, ⟨22,4,false,(73409/100000)⟩, ⟨23,0,true,(79093/500000)⟩, ⟨24,2,false,(711827/1000000)⟩, ⟨24,11,false,(469983/1000000)⟩, ⟨25,4,false,(711827/1000000)⟩, ⟨26,12,true,(37799/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨27,1,true,(37799/250000)⟩, ⟨28,4,true,(622973/1000000)⟩, ⟨29,2,true,(611573/1000000)⟩, ⟨29,5,true,(66437/100000)⟩, ⟨30,0,false,(20067/62500)⟩, ⟨31,2,true,(622973/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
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
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-348260098593/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-27799930851/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24377681027/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-154719158787/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-778965411/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-38880013149/100000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-5197781377/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2102356441/10000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4243655653/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4825788597/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-6539592133/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-83983374319/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-368007822571/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-297261246029/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-140194967907/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-286145077479/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-332702079/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-419983281229/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨149, false, (69914626111/200000000000)⟩, ⟨145, false, (365097502319/1000000000000)⟩, ⟨389, false, (598754169791/1000000000000)⟩, ⟨138, false, (285319229/488281250)⟩, ⟨135, false, (711827/1000000)⟩, ⟨345, false, (377027/1000000)⟩, ⟨128, false, (11365966531/15625000000)⟩, ⟨258, false, (3669130849889/5500000000000)⟩, ⟨125, false, (308897686067/500000000000)⟩, ⟨249, false, (212201/250000)⟩, ⟨124, false, (2385577293/3125000000)⟩, ⟨245, false, (554899666979/1000000000000)⟩, ⟨123, false, (433524179049/1000000000000)⟩, ⟨235, false, (560631/1000000)⟩, ⟨15, false, (437839804911/1000000000000)⟩, ⟨38, false, (427070870397/1000000000000)⟩, ⟨13, false, (437839804911/1000000000000)⟩, ⟨35, false, (711827/1000000)⟩, ⟨23, false, (11250182277/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨568, true, (297261246029/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (22761286339/200000000000)⟩, ⟨456, true, (275756922609/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (2859031547951/11000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (622973/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (22581178093/62500000000)⟩, ⟨134, true, (634902497681/1000000000000)⟩, ⟨345, true, (288173/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (46463048549/100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (652071737843/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (532512545763/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (12532122989/100000000000)⟩, ⟨45, true, (403616806691/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (622973/1000000)⟩, ⟨34, true, (447735751751/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (33364919929/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (69914626111/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((69914626111/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (365097502319/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((365097502319/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (598754169791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((598754169791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (285319229/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((285319229/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (711827/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((711827/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (377027/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((377027/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (11365966531/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((11365966531/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (3669130849889/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((3669130849889/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (308897686067/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((308897686067/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (212201/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((212201/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (2385577293/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((2385577293/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (554899666979/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((554899666979/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (433524179049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((433524179049/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (560631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((560631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (437839804911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((437839804911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (427070870397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((427070870397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (437839804911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((437839804911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (711827/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((711827/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (11250182277/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((11250182277/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (297261246029/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-297261246029/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (22761286339/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-22761286339/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (275756922609/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-275756922609/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (2859031547951/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-2859031547951/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (622973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-622973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (22581178093/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-22581178093/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (634902497681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-634902497681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (288173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-288173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (46463048549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-46463048549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (652071737843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-652071737843/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (532512545763/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-532512545763/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,8) false (12532122989/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 true
              [(1,[11]), (-1,[0]), (-1,[3, 10]), (1,[0, 10])] ((-12532122989/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (403616806691/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-403616806691/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (622973/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-622973/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (447735751751/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-447735751751/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (33364919929/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-33364919929/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (-1,[36, 48]), (1,[38, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(1,[35, 567]), (-1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(-1,[245, 157]), (1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(-1,[27, 157]), (-1,[57, 127]), (1,[17, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 5 1 7
def clause : Clause := [[(1,[15, 267]), (-1,[157, 26]), (-1,[17, 256]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 4 0 5 1 7
def clause : Clause := [[(1,[15, 347]), (-1,[157, 34]), (-1,[17, 345]), (-1,[57, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [[(-1,[26, 137]), (-1,[267, 13]), (1,[67, 123]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (-1,[567, 134]), (1,[467, 135]), (-1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 5 0 3 1 6
def clause : Clause := [[(1,[13, 456]), (-1,[136, 45]), (-1,[16, 345]), (-1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 0 2 5 6
def clause : Clause := [[(-1,[25, 467]), (-1,[256, 47]), (1,[56, 247]), (-1,[26, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 8 0 5 1 7
def clause : Clause := [[(1,[15, 478]), (-1,[157, 48]), (-1,[17, 458]), (-1,[57, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 9 0 2 3 1
def clause : Clause := [[(1,[23, 149]), (-1,[123, 49]), (1,[13, 249]), (-1,[12, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 9 0 3 1 6
def clause : Clause := [[(1,[13, 469]), (-1,[136, 49]), (-1,[16, 349]), (-1,[36, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 9 0 5 1 7
def clause : Clause := [[(1,[15, 479]), (-1,[157, 49]), (1,[17, 459]), (-1,[57, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (1,[567, 49]), (-1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 5 6 3 4 7 8
def clause : Clause := [[(1,[347, 568]), (-1,[478, 356]), (-1,[378, 456]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 45, 22], ⟨17, false, (787/3125)⟩⟩, ⟨.polynomial 1, [14, 43, 39], ⟨356, false, (374631/1000000)⟩⟩, ⟨.polynomial 2, [14, 44, 33], ⟨126, false, (9901/40000)⟩⟩, ⟨.polynomial 3, [43, 41, 31], ⟨245, true, (115439/250000)⟩⟩, ⟨.polynomial 3, [15, 44, 42], ⟨456, false, (3689/10000)⟩⟩, ⟨.polynomial 4, [43, 42, 26], ⟨258, true, (483261/1000000)⟩⟩, ⟨.polynomial 4, [13, 44, 43], ⟨568, false, (96223/200000)⟩⟩, ⟨.polynomial 5, [41, 36, 30], ⟨349, true, (273649/500000)⟩⟩]
def state0 : List Endpoint := [⟨349, true, (273649/500000)⟩, ⟨568, false, (96223/200000)⟩, ⟨258, true, (483261/1000000)⟩, ⟨456, false, (3689/10000)⟩, ⟨245, true, (115439/250000)⟩, ⟨126, false, (9901/40000)⟩, ⟨356, false, (374631/1000000)⟩, ⟨17, false, (787/3125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [38, 37, 27], ⟨389, true, (445911/1000000)⟩⟩, ⟨.polynomial 6, [11, 38, 28], ⟨378, false, (82551/200000)⟩⟩, ⟨.polynomial 7, [37, 34, 32], ⟨145, true, (149903/500000)⟩⟩, ⟨.polynomial 7, [12, 35, 33], ⟨457, false, (89549/500000)⟩⟩, ⟨.polynomial 8, [12, 36, 32], ⟨479, false, (81787/500000)⟩⟩, ⟨.polynomial 9, [63, 56, 61, 59, 28], ⟨46, true, (12479/100000)⟩⟩, ⟨.polynomial 10, [63, 57, 62, 58, 29], ⟨56, true, (251621/1000000)⟩⟩, ⟨.polynomial 11, [68, 9, 66, 54, 21], ⟨25, true, (239991/1000000)⟩⟩]
def state1 : List Endpoint := [⟨25, true, (239991/1000000)⟩, ⟨56, true, (251621/1000000)⟩, ⟨46, true, (12479/100000)⟩, ⟨479, false, (81787/500000)⟩, ⟨457, false, (89549/500000)⟩, ⟨145, true, (149903/500000)⟩, ⟨378, false, (82551/200000)⟩, ⟨389, true, (445911/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 12, [57, 54, 56, 55, 27], ⟨126, true, (46789/250000)⟩⟩, ⟨.polynomial 13, [67, 48, 65, 52, 33], ⟨346, true, (229959/1000000)⟩⟩, ⟨.polynomial 14, [67, 49, 66, 50, 16], ⟨13, true, (154649/500000)⟩⟩, ⟨.polynomial 14, [68, 50, 67, 51, 35], ⟨356, true, (132323/500000)⟩⟩, ⟨.polynomial 15, [70, 46, 67, 53, 25], ⟨48, true, (21/100)⟩⟩, ⟨.polynomial 16, [31, 16, 61, 10, 17], ⟨146, false, (549491/1000000)⟩⟩, ⟨.polynomial 17, [57, 48, 55, 11, 27], ⟨148, true, (230561/1000000)⟩⟩, ⟨.polynomial 18, [7, 45, 68, 62, 37], ⟨257, true, (74833/500000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (74833/500000)⟩, ⟨148, true, (230561/1000000)⟩, ⟨146, false, (549491/1000000)⟩, ⟨48, true, (21/100)⟩, ⟨356, true, (132323/500000)⟩, ⟨13, true, (154649/500000)⟩, ⟨346, true, (229959/1000000)⟩, ⟨126, true, (46789/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 19, [73, 46, 69, 56, 38], ⟨357, true, (132323/500000)⟩⟩, ⟨.polynomial 20, [10, 0, 70, 5, 42], ⟨567, true, (32031/250000)⟩⟩, ⟨.polynomial 21, [73, 48, 71, 15, 14], ⟨15, true, (73053/200000)⟩⟩, ⟨.polynomial 21, [74, 49, 72, 16, 41], ⟨457, true, (149411/1000000)⟩⟩, ⟨.polynomial 22, [24, 50, 4, 17, 16], ⟨125, true, (61289/125000)⟩⟩, ⟨.polynomial 23, [10, 18, 2, 64, 33], ⟨14, true, (456061/1000000)⟩⟩, ⟨.polynomial 24, [0, 52, 3, 54, 31], ⟨17, true, (209213/1000000)⟩⟩, ⟨.polynomial 24, [1, 53, 4, 55, 30], ⟨145, true, (3033/10000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (3033/10000)⟩, ⟨17, true, (209213/1000000)⟩, ⟨14, true, (456061/1000000)⟩, ⟨125, true, (61289/125000)⟩, ⟨457, true, (149411/1000000)⟩, ⟨15, true, (73053/200000)⟩, ⟨567, true, (32031/250000)⟩, ⟨357, true, (132323/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 25, [73, 63, 15, 67, 44], ⟨146, true, (16559/40000)⟩⟩, ⟨.polynomial 26, [4, 64, 16, 65, 45], ⟨156, true, (93531/250000)⟩⟩, ⟨.polynomial 27, [75, 56, 5, 58, 35], ⟨127, true, (58199/200000)⟩⟩, ⟨.polynomial 28, [21, 73, 20, 75, 30], ⟨26, true, (94893/1000000)⟩⟩, ⟨.polynomial 29, [76, 16, 74, 18, 31], ⟨236, true, (12469/100000)⟩⟩, ⟨.polynomial 30, [77, 3, 75, 4, 32], ⟨126, true, (4967/25000)⟩⟩, ⟨.polynomial 30, [78, 4, 76, 5, 35], ⟨456, true, (37013/125000)⟩⟩, ⟨.polynomial 31, [91, 61, 84, 4, 38], ⟨257, true, (156743/1000000)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (156743/1000000)⟩, ⟨456, true, (37013/125000)⟩, ⟨126, true, (4967/25000)⟩, ⟨236, true, (12469/100000)⟩, ⟨26, true, (94893/1000000)⟩, ⟨127, true, (58199/200000)⟩, ⟨156, true, (93531/250000)⟩, ⟨146, true, (16559/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨257, true, (156743/1000000)⟩, ⟨456, true, (37013/125000)⟩, ⟨126, true, (4967/25000)⟩, ⟨236, true, (12469/100000)⟩, ⟨26, true, (94893/1000000)⟩, ⟨145, true, (3033/10000)⟩, ⟨17, true, (209213/1000000)⟩, ⟨14, true, (456061/1000000)⟩, ⟨457, true, (149411/1000000)⟩, ⟨15, true, (73053/200000)⟩, ⟨567, true, (32031/250000)⟩, ⟨357, true, (132323/500000)⟩, ⟨148, true, (230561/1000000)⟩, ⟨146, false, (549491/1000000)⟩, ⟨48, true, (21/100)⟩, ⟨13, true, (154649/500000)⟩, ⟨346, true, (229959/1000000)⟩, ⟨25, true, (239991/1000000)⟩, ⟨479, false, (81787/500000)⟩, ⟨457, false, (89549/500000)⟩, ⟨378, false, (82551/200000)⟩, ⟨389, true, (445911/1000000)⟩, ⟨349, true, (273649/500000)⟩, ⟨568, false, (96223/200000)⟩, ⟨456, false, (3689/10000)⟩, ⟨245, true, (115439/250000)⟩, ⟨126, false, (9901/40000)⟩, ⟨17, false, (787/3125)⟩, ⟨149, false, (69914626111/200000000000)⟩, ⟨145, false, (365097502319/1000000000000)⟩, ⟨138, false, (285319229/488281250)⟩, ⟨125, false, (308897686067/500000000000)⟩, ⟨249, false, (212201/250000)⟩, ⟨124, false, (2385577293/3125000000)⟩, ⟨245, false, (554899666979/1000000000000)⟩, ⟨123, false, (433524179049/1000000000000)⟩, ⟨15, false, (437839804911/1000000000000)⟩, ⟨23, false, (11250182277/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (622973/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (22581178093/62500000000)⟩, ⟨134, true, (634902497681/1000000000000)⟩, ⟨345, true, (288173/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (652071737843/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (622973/1000000)⟩, ⟨34, true, (447735751751/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 27, 28, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 43, 48, 49, 50, 51, 52, 54, 58, 59, 62, 64, 65, 66, 69, 71, 72, 73, 74, 75, 76, 78, 80, 81, 83, 85, 88, 89, 90, 93, 94] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 32, [27, 19, 54, 40, 39], ⟨47, false, (39199/100000)⟩⟩, ⟨.polynomial 33, [48, 40, 12, 41, 20], ⟨137, true, (325033/1000000)⟩⟩, ⟨.polynomial 34, [41, 61, 42, 19, 10, 60, 31], ⟨27, true, (170259/1000000)⟩⟩, ⟨.polynomial 35, [4, 61, 53, 10, 54, 12, 37], ⟨16, true, (93639/500000)⟩⟩, ⟨.polynomial 36, [52, 57, 16, 59, 50, 0, 34], ⟨46, true, (167549/1000000)⟩⟩, ⟨.polynomial 37, [30, 11, 10, 2, 57, 59, 4], ⟨125, true, (53289/100000)⟩⟩, ⟨.polynomial 38, [11, 10, 15, 57, 13, 56, 32], ⟨45, true, (424863/1000000)⟩⟩, ⟨.polynomial 39, [46, 11, 13, 57, 61, 9, 43], ⟨267, true, (53397/500000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (53397/500000)⟩, ⟨45, true, (424863/1000000)⟩, ⟨125, true, (53289/100000)⟩, ⟨46, true, (167549/1000000)⟩, ⟨16, true, (93639/500000)⟩, ⟨27, true, (170259/1000000)⟩, ⟨137, true, (325033/1000000)⟩, ⟨47, false, (39199/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 40, [47, 65, 14, 57, 62, 56, 44], ⟨347, true, (367657/1000000)⟩⟩, ⟨.polynomial 41, [13, 7, 1, 24, 6, 53, 44], ⟨67, true, (183861/1000000)⟩⟩, ⟨.polynomial 42, [35, 54, 60, 58, 61, 55, 45], ⟨456, true, (5764/15625)⟩⟩, ⟨.polynomial 42, [36, 55, 61, 59, 62, 56, 35], ⟨123, true, (5419/12500)⟩⟩, ⟨.polynomial 42, [36, 47, 37, 56, 62, 60, 63], ⟨135, false, (155747/250000)⟩⟩, ⟨.polynomial 43, [38, 11, 21, 1, 13, 61, 0], ⟨247, true, (31539/62500)⟩⟩, ⟨.polynomial 44, [3, 12, 24, 62, 22, 58, 1], ⟨467, true, (345343/1000000)⟩⟩, ⟨.polynomial 45, [40, 59, 20, 18, 9, 31, 48], ⟨356, true, (3329/12500)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (3329/12500)⟩, ⟨467, true, (345343/1000000)⟩, ⟨247, true, (31539/62500)⟩, ⟨135, false, (155747/250000)⟩, ⟨123, true, (5419/12500)⟩, ⟨456, true, (5764/15625)⟩, ⟨67, true, (183861/1000000)⟩, ⟨347, true, (367657/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 46, [60, 9, 12, 65, 71, 21, 40], ⟨13, true, (164933/500000)⟩⟩, ⟨.polynomial 47, [55, 65, 38, 57, 60, 29, 45], ⟨378, true, (87219/250000)⟩⟩, ⟨.polynomial 47, [56, 66, 39, 58, 61, 30, 38], ⟨149, true, (18467/62500)⟩⟩, ⟨.polynomial 48, [13, 14, 28, 70, 77, 8, 32], ⟨25, true, (143371/500000)⟩⟩, ⟨.polynomial 49, [0, 60, 29, 6, 78, 28, 51], ⟨47, true, (36401/100000)⟩⟩, ⟨.polynomial 49, [52, 20, 1, 61, 79, 29, 30], ⟨247, false, (551949/1000000)⟩⟩, ⟨.polynomial 50, [2, 7, 72, 1, 26, 30, 0], ⟨56, true, (266429/1000000)⟩⟩, ⟨.polynomial 51, [10, 22, 79, 63, 6, 31, 14], ⟨15, false, (46573/125000)⟩⟩]
def state7 : List Endpoint := [⟨15, false, (46573/125000)⟩, ⟨56, true, (266429/1000000)⟩, ⟨247, false, (551949/1000000)⟩, ⟨47, true, (36401/100000)⟩, ⟨25, true, (143371/500000)⟩, ⟨149, true, (18467/62500)⟩, ⟨378, true, (87219/250000)⟩, ⟨13, true, (164933/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨15, false, (46573/125000)⟩, ⟨56, true, (266429/1000000)⟩, ⟨149, true, (18467/62500)⟩, ⟨378, true, (87219/250000)⟩, ⟨13, true, (164933/500000)⟩, ⟨356, true, (3329/12500)⟩, ⟨135, false, (155747/250000)⟩, ⟨123, true, (5419/12500)⟩, ⟨456, true, (5764/15625)⟩, ⟨67, true, (183861/1000000)⟩, ⟨347, true, (367657/1000000)⟩, ⟨16, true, (93639/500000)⟩, ⟨47, false, (39199/100000)⟩, ⟨17, true, (209213/1000000)⟩, ⟨457, true, (149411/1000000)⟩, ⟨15, true, (73053/200000)⟩, ⟨148, true, (230561/1000000)⟩, ⟨48, true, (21/100)⟩, ⟨479, false, (81787/500000)⟩, ⟨349, true, (273649/500000)⟩, ⟨568, false, (96223/200000)⟩, ⟨17, false, (787/3125)⟩, ⟨149, false, (69914626111/200000000000)⟩, ⟨249, false, (212201/250000)⟩, ⟨23, false, (11250182277/62500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (622973/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 5, 6, 7, 8, 11, 12, 13, 14, 15, 20, 23, 30, 32, 33, 36, 38, 42, 46, 47, 51, 52, 56, 61, 63, 64, 65, 66, 68, 70, 78, 79, 80, 82] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 51, [6, 12, 33, 26, 4, 14, 15], ⟨347, false, (23439/62500)⟩⟩, ⟨.polynomial 51, [7, 13, 34, 27, 16, 11, 15], ⟨13, false, (2783/8000)⟩⟩, ⟨.polynomial 52, [27, 19, 15, 30, 33, 18, 2], ⟨478, true, (40547/250000)⟩⟩, ⟨.polynomial 53, [27, 25, 1, 26, 37, 22, 10], ⟨49, false, (88607/125000)⟩⟩, ⟨.polynomial 54, [37, 6, 19, 23, 8, 31, 10], ⟨49, true, (332797/500000)⟩⟩, ⟨.polynomial 54, [11, 1, 38, 7, 20, 24, 9], ⟨459, false, (10919/62500)⟩⟩, ⟨.polynomial 55, [35, 1, 17, 25, 38, 8, 4], ⟨469, true, (110313/200000)⟩⟩, ⟨.polynomial 56, [32, 2, 38, 9, 28, 1, 7], ⟨479, true, (60901/500000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (60901/500000)⟩, ⟨469, true, (110313/200000)⟩, ⟨459, false, (10919/62500)⟩, ⟨49, true, (332797/500000)⟩, ⟨49, false, (88607/125000)⟩, ⟨478, true, (40547/250000)⟩, ⟨13, false, (2783/8000)⟩, ⟨347, false, (23439/62500)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 56, [33, 3, 39, 10, 8, 26, 29], ⟨459, true, (22581/200000)⟩⟩, ⟨.polynomial 57, [10, 1, 18, 0, 40, 2, 5], ⟨567, true, (147429/1000000)⟩⟩, ⟨.polynomial 58, [7, 15, 13, 18, 40, 0, 30], ⟨347, true, (192889/500000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (192889/500000)⟩, ⟨567, true, (147429/1000000)⟩, ⟨459, true, (22581/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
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
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 0) (u := 10) (low := (192889/500000)) (high := (23439/62500))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(2118143/5500000),false⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmppmpmph
