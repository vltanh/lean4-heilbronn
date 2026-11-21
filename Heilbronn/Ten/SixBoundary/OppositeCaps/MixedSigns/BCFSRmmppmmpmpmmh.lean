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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmppmmpmpmm

/-! The scalar contradiction of the BC/FS route Rmmppmmpmpmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmmh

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

def splitBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((338882887/502000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13651/50000),(161721/250000)), ((586423/1000000),(220/251)), ((715409/1000000),1), ((31/251),(515359/1000000)), ((31/251),(47869/100000)), ((97731/125000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-95853171271/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1145293861837/31375000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-26962752963/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-174067179/3150050000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13946111510447/125500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-54753182459/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5420957239589/50200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4649459638163/31375000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-756520253667/25100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10014491/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (5409680089/7875125000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (39489101443361/100400000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨269, false, (21605027/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨349, true, (4600417157231447/12600200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (17866761/63001000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5409680089/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5409680089/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43794402571/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43794402571/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (56999765263/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((56999765263/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (39489101443361/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((39489101443361/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51938619837/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51938619837/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (75891763649315573/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((75891763649315573/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (101856630503/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((101856630503/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (293343164359823/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((293343164359823/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (5212468689/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((5212468689/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6665679427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6665679427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (4600417157231447/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-4600417157231447/12600200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (61137920571807/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-61137920571807/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (69002234737/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-69002234737/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (17866761/63001000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-17866761/63001000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (212962918298801/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-212962918298801/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 2 6 7
def clause : Clause := [[(-1,[26, 137]), (-1,[267, 13]), (1,[67, 123]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(1,[14, 578]), (-1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 8 0 4 1 9
def clause : Clause := [[(-1,[14, 789]), (-1,[149, 78]), (-1,[19, 478]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 61, 44], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [88, 60, 86, 64, 14], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [68, 63, 67, 64, 16], ⟨126, true, (27369/200000)⟩⟩, ⟨.polynomial 3, [68, 63, 66, 64, 17], ⟨269, true, (150237/1000000)⟩⟩, ⟨.polynomial 4, [87, 52, 84, 57, 31], ⟨346, true, (29117/200000)⟩⟩, ⟨.polynomial 5, [87, 53, 85, 55, 32], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 6, [75, 58, 73, 59, 24], ⟨138, true, (125121/1000000)⟩⟩, ⟨.polynomial 7, [60, 44, 58, 47, 11], ⟨347, true, (25031/125000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (25031/125000)⟩, ⟨138, true, (125121/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨346, true, (29117/200000)⟩, ⟨269, true, (150237/1000000)⟩, ⟨126, true, (27369/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 44, 60, 47, 17], ⟨148, true, (118777/500000)⟩⟩, ⟨.polynomial 9, [91, 54, 85, 63, 17], ⟨45, true, (210537/1000000)⟩⟩, ⟨.polynomial 10, [91, 55, 86, 63, 18], ⟨14, true, (70661/250000)⟩⟩, ⟨.polynomial 11, [0, 46, 87, 51, 17], ⟨17, true, (83/625)⟩⟩, ⟨.polynomial 12, [85, 51, 84, 3, 36], ⟨189, true, (26543/200000)⟩⟩, ⟨.polynomial 13, [79, 48, 75, 53, 19], ⟨127, true, (104779/500000)⟩⟩, ⟨.polynomial 14, [67, 49, 64, 54, 20], ⟨137, true, (269679/1000000)⟩⟩, ⟨.polynomial 15, [80, 48, 76, 53, 26], ⟨456, true, (120577/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (120577/1000000)⟩, ⟨137, true, (269679/1000000)⟩, ⟨127, true, (104779/500000)⟩, ⟨189, true, (26543/200000)⟩, ⟨17, true, (83/625)⟩, ⟨14, true, (70661/250000)⟩, ⟨45, true, (210537/1000000)⟩, ⟨148, true, (118777/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 55, 88, 79, 39], ⟨129, true, (115473/1000000)⟩⟩, ⟨.polynomial 17, [80, 46, 72, 54, 20], ⟨279, true, (65087/500000)⟩⟩, ⟨.polynomial 18, [53, 105, 58, 104, 61, 103, 24], ⟨27, true, (129023/1000000)⟩⟩, ⟨.polynomial 19, [54, 102, 59, 101, 62, 100, 25], ⟨37, true, (146733/500000)⟩⟩, ⟨.polynomial 20, [49, 10, 56, 95, 57, 94, 41], ⟨478, true, (108943/1000000)⟩⟩, ⟨.polynomial 21, [5, 106, 82, 10, 86, 97, 35], ⟨16, true, (105339/1000000)⟩⟩, ⟨.polynomial 22, [61, 106, 5, 100, 85, 0, 35], ⟨69, true, (125261/1000000)⟩⟩, ⟨.polynomial 23, [77, 11, 68, 3, 76, 98, 31], ⟨47, true, (88369/500000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (88369/500000)⟩, ⟨69, true, (125261/1000000)⟩, ⟨16, true, (105339/1000000)⟩, ⟨478, true, (108943/1000000)⟩, ⟨37, true, (146733/500000)⟩, ⟨27, true, (129023/1000000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (115473/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 20, 72, 87, 19, 7, 39], ⟨146, true, (229537/1000000)⟩⟩, ⟨.polynomial 25, [111, 73, 86, 106, 109, 75, 41], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 26, [110, 11, 84, 107, 7, 74, 42], ⟨67, true, (19099/200000)⟩⟩, ⟨.polynomial 27, [105, 20, 98, 80, 104, 75, 54], ⟨468, true, (4461/31250)⟩⟩, ⟨.polynomial 28, [2, 21, 99, 78, 102, 76, 55], ⟨568, true, (70581/500000)⟩⟩, ⟨.polynomial 29, [2, 22, 99, 77, 100, 14, 56], ⟨678, true, (95419/1000000)⟩⟩, ⟨.polynomial 30, [29, 78, 91, 83, 95, 80, 46], ⟨456, true, (25229/125000)⟩⟩, ⟨.polynomial 31, [96, 16, 89, 84, 95, 79, 47], ⟨467, true, (81561/500000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (81561/500000)⟩, ⟨456, true, (25229/125000)⟩, ⟨678, true, (95419/1000000)⟩, ⟨568, true, (70581/500000)⟩, ⟨468, true, (4461/31250)⟩, ⟨67, true, (19099/200000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨146, true, (229537/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [71, 100, 15, 27, 95, 80, 45], ⟨369, true, (122419/1000000)⟩⟩, ⟨.polynomial 33, [115, 72, 109, 84, 114, 74, 41], ⟨49, true, (63409/200000)⟩⟩, ⟨.polynomial 34, [121, 67, 0, 95, 32, 3, 46], ⟨56, true, (73111/500000)⟩⟩, ⟨.polynomial 35, [122, 67, 98, 110, 33, 78, 58], ⟨257, true, (15477/125000)⟩⟩, ⟨.polynomial 36, [119, 71, 89, 111, 117, 79, 60], ⟨357, true, (162063/1000000)⟩⟩, ⟨.polynomial 37, [28, 112, 110, 80, 114, 72, 61], ⟨578, true, (98257/1000000)⟩⟩, ⟨.polynomial 38, [77, 95, 21, 10, 101, 69, 51], ⟨689, true, (61023/500000)⟩⟩, ⟨.polynomial 39, [105, 68, 78, 95, 22, 18, 51], ⟨178, true, (161267/1000000)⟩⟩]
def state4 : List Endpoint := [⟨178, true, (161267/1000000)⟩, ⟨689, true, (61023/500000)⟩, ⟨578, true, (98257/1000000)⟩, ⟨357, true, (162063/1000000)⟩, ⟨257, true, (15477/125000)⟩, ⟨56, true, (73111/500000)⟩, ⟨49, true, (63409/200000)⟩, ⟨369, true, (122419/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [122, 70, 116, 87, 121, 72, 48], ⟨79, true, (2907/25000)⟩⟩, ⟨.polynomial 41, [94, 70, 34, 78, 93, 71, 46], ⟨379, true, (102149/1000000)⟩⟩, ⟨.polynomial 42, [120, 113, 14], ⟨48, true, (20547/62500)⟩⟩, ⟨.polynomial 43, [19, 2, 80], ⟨49, true, (193009/500000)⟩⟩, ⟨.polynomial 44, [119, 32, 79], ⟨15, true, (797/2500)⟩⟩, ⟨.polynomial 45, [120, 4, 77], ⟨59, true, (7557/25000)⟩⟩, ⟨.polynomial 46, [117, 23, 7], ⟨89, true, (340307/1000000)⟩⟩, ⟨.polynomial 47, [115, 43, 14], ⟨239, true, (45707/125000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (45707/125000)⟩, ⟨89, true, (340307/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨15, true, (797/2500)⟩, ⟨49, true, (193009/500000)⟩, ⟨48, true, (20547/62500)⟩, ⟨379, true, (102149/1000000)⟩, ⟨79, true, (2907/25000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨239, true, (45707/125000)⟩, ⟨89, true, (340307/1000000)⟩, ⟨59, true, (7557/25000)⟩, ⟨15, true, (797/2500)⟩, ⟨49, true, (193009/500000)⟩, ⟨48, true, (20547/62500)⟩, ⟨379, true, (102149/1000000)⟩, ⟨79, true, (2907/25000)⟩, ⟨178, true, (161267/1000000)⟩, ⟨689, true, (61023/500000)⟩, ⟨578, true, (98257/1000000)⟩, ⟨357, true, (162063/1000000)⟩, ⟨257, true, (15477/125000)⟩, ⟨56, true, (73111/500000)⟩, ⟨369, true, (122419/1000000)⟩, ⟨467, true, (81561/500000)⟩, ⟨456, true, (25229/125000)⟩, ⟨678, true, (95419/1000000)⟩, ⟨568, true, (70581/500000)⟩, ⟨146, true, (229537/1000000)⟩, ⟨478, true, (108943/1000000)⟩, ⟨37, true, (146733/500000)⟩, ⟨27, true, (129023/1000000)⟩, ⟨279, true, (65087/500000)⟩, ⟨129, true, (115473/1000000)⟩, ⟨127, true, (104779/500000)⟩, ⟨189, true, (26543/200000)⟩, ⟨17, true, (83/625)⟩, ⟨347, true, (25031/125000)⟩, ⟨138, true, (125121/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨346, true, (29117/200000)⟩, ⟨269, true, (150237/1000000)⟩, ⟨126, true, (27369/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 27, 28, 29, 30, 31, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 100, 101, 102, 105, 106, 109, 111, 113, 114, 115, 119, 120, 123, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [84, 82, 16], ⟨245, true, (48479/125000)⟩⟩, ⟨.polynomial 49, [13, 26, 66], ⟨125, true, (213187/500000)⟩⟩, ⟨.polynomial 50, [84, 82, 20], ⟨258, true, (163581/500000)⟩⟩, ⟨.polynomial 51, [15, 26, 66], ⟨259, true, (34699/100000)⟩⟩, ⟨.polynomial 52, [85, 84, 21], ⟨278, true, (281419/1000000)⟩⟩, ⟨.polynomial 53, [85, 37, 14], ⟨289, true, (365283/1000000)⟩⟩, ⟨.polynomial 54, [34, 12, 72], ⟨349, true, (395397/1000000)⟩⟩, ⟨.polynomial 55, [27, 73, 68], ⟨489, true, (294943/1000000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (294943/1000000)⟩, ⟨349, true, (395397/1000000)⟩, ⟨289, true, (365283/1000000)⟩, ⟨278, true, (281419/1000000)⟩, ⟨259, true, (34699/100000)⟩, ⟨258, true, (163581/500000)⟩, ⟨125, true, (213187/500000)⟩, ⟨245, true, (48479/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [73, 18, 16], ⟨158, true, (88131/250000)⟩⟩, ⟨.polynomial 57, [12, 46], ⟨16, true, (117209/1000000)⟩⟩, ⟨.polynomial 58, [12, 46], ⟨69, true, (25591/200000)⟩⟩, ⟨.polynomial 59, [14], ⟨13, true, (797/2500)⟩⟩, ⟨.polynomial 60, [84], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 60, [91], ⟨145, false, (391057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [74, 45, 104, 106, 17, 90, 86], ⟨156, true, (7861/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 46, 105, 107, 104, 26, 86], ⟨567, true, (25193/250000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (25193/250000)⟩, ⟨156, true, (7861/25000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (797/2500)⟩, ⟨69, true, (25591/200000)⟩, ⟨16, true, (117209/1000000)⟩, ⟨158, true, (88131/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 90, 6, 108, 17, 89, 42], ⟨689, true, (33361/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 31, 6, 109, 22, 94, 9], ⟨468, true, (75291/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 83, 45, 107, 112, 97, 96], ⟨347, true, (58571/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [73, 84, 46, 108, 110, 94, 48], ⟨378, true, (48763/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 83, 27, 109, 115, 102, 52], ⟨267, true, (20213/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [74, 84, 28, 110, 26, 91, 13], ⟨478, true, (38669/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 5, 11, 109, 121, 108, 22], ⟨236, true, (12193/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [72, 53, 105, 0, 119, 11, 26], ⟨16, true, (157451/1000000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (157451/1000000)⟩, ⟨236, true, (12193/100000)⟩, ⟨478, true, (38669/250000)⟩, ⟨267, true, (20213/200000)⟩, ⟨378, true, (48763/500000)⟩, ⟨347, true, (58571/250000)⟩, ⟨468, true, (75291/500000)⟩, ⟨689, true, (33361/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 54, 106, 1, 46, 45, 113], ⟨67, true, (15621/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 99, 58, 2, 108, 18, 92], ⟨469, true, (90403/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 100, 59, 3, 23, 101, 17], ⟨568, true, (173941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 101, 60, 4, 22, 7, 35], ⟨678, true, (67607/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 102, 61, 5, 51, 34, 90], ⟨679, true, (20027/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 103, 62, 6, 23, 102, 55], ⟨689, true, (8669/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [77, 46, 112, 114, 64, 34, 32], ⟨69, true, (35527/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [78, 47, 113, 115, 116, 29], ⟨126, true, (18799/125000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (18799/125000)⟩, ⟨69, true, (35527/200000)⟩, ⟨689, true, (8669/62500)⟩, ⟨679, true, (20027/200000)⟩, ⟨678, true, (67607/500000)⟩, ⟨568, true, (173941/1000000)⟩, ⟨469, true, (90403/250000)⟩, ⟨67, true, (15621/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨126, true, (18799/125000)⟩, ⟨69, true, (35527/200000)⟩, ⟨689, true, (8669/62500)⟩, ⟨679, true, (20027/200000)⟩, ⟨678, true, (67607/500000)⟩, ⟨568, true, (173941/1000000)⟩, ⟨469, true, (90403/250000)⟩, ⟨67, true, (15621/125000)⟩, ⟨16, true, (157451/1000000)⟩, ⟨236, true, (12193/100000)⟩, ⟨478, true, (38669/250000)⟩, ⟨267, true, (20213/200000)⟩, ⟨347, true, (58571/250000)⟩, ⟨468, true, (75291/500000)⟩, ⟨567, true, (25193/250000)⟩, ⟨156, true, (7861/25000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (797/2500)⟩, ⟨259, true, (34699/100000)⟩, ⟨125, true, (213187/500000)⟩, ⟨245, true, (48479/125000)⟩, ⟨15, true, (797/2500)⟩, ⟨379, true, (102149/1000000)⟩, ⟨357, true, (162063/1000000)⟩, ⟨257, true, (15477/125000)⟩, ⟨56, true, (73111/500000)⟩, ⟨369, true, (122419/1000000)⟩, ⟨467, true, (81561/500000)⟩, ⟨456, true, (25229/125000)⟩, ⟨146, true, (229537/1000000)⟩, ⟨129, true, (115473/1000000)⟩, ⟨138, true, (125121/1000000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 28, 30, 31, 35, 38, 43, 44, 45, 46, 47, 48, 51, 56, 61, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [43, 29, 75, 77, 76, 19], ⟨269, true, (32147/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [44, 30, 76, 78, 42, 65], ⟨469, false, (295731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,9, true⟩, [45, 31, 77, 79, 33, 64, 61], ⟨169, true, (517/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 33, 3, 80, 82, 74, 35], ⟨368, true, (12051/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 62, 27, 28, 22, 26, 85], ⟨17, true, (151519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [42, 63, 28, 29, 73, 20, 2], ⟨167, true, (65421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [22, 66, 69, 72, 97, 96, 95], ⟨27, true, (78209/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 67, 70, 73, 94, 93, 25], ⟨37, true, (19799/50000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (19799/50000)⟩, ⟨27, true, (78209/500000)⟩, ⟨167, true, (65421/500000)⟩, ⟨17, true, (151519/1000000)⟩, ⟨368, true, (12051/125000)⟩, ⟨169, true, (517/4000)⟩, ⟨469, false, (295731/500000)⟩, ⟨269, true, (32147/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [24, 68, 71, 74, 51, 50], ⟨247, false, (602843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [25, 69, 72, 75, 87, 29], ⟨127, true, (115817/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [26, 70, 73, 76, 82, 80], ⟨137, true, (135619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [27, 71, 74, 77, 82, 80, 43], ⟨378, true, (50319/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [10, 15, 73, 40, 88, 11], ⟨279, true, (8923/62500)⟩⟩, ⟨.polynomial 61, [104, 56], ⟨25, true, (94073/500000)⟩⟩, ⟨.polynomial 62, [25, 17], ⟨249, true, (14161/20000)⟩⟩, ⟨.polynomial 63, [100, 23, 83], ⟨13, true, (343451/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (343451/1000000)⟩, ⟨249, true, (14161/20000)⟩, ⟨25, true, (94073/500000)⟩, ⟨279, true, (8923/62500)⟩, ⟨378, true, (50319/500000)⟩, ⟨137, true, (135619/500000)⟩, ⟨127, true, (115817/500000)⟩, ⟨247, false, (602843/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [99, 96, 29], ⟨48, true, (168291/500000)⟩⟩, ⟨.polynomial 65, [99, 12, 77], ⟨15, true, (337519/1000000)⟩⟩, ⟨.polynomial 66, [44, 98, 23], ⟨58, true, (413163/1000000)⟩⟩, ⟨.polynomial 67, [26, 99, 23], ⟨78, true, (176591/500000)⟩⟩, ⟨.polynomial 68, [100, 21, 22], ⟨89, true, (409339/1000000)⟩⟩, ⟨.polynomial 69, [30, 21, 89], ⟨123, true, (182661/500000)⟩⟩, ⟨.polynomial 70, [31, 21, 49], ⟨239, true, (101271/250000)⟩⟩, ⟨.polynomial 71, [100, 34, 51], ⟨247, true, (357187/1000000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (357187/1000000)⟩, ⟨239, true, (101271/250000)⟩, ⟨123, true, (182661/500000)⟩, ⟨89, true, (409339/1000000)⟩, ⟨78, true, (176591/500000)⟩, ⟨58, true, (413163/1000000)⟩, ⟨15, true, (337519/1000000)⟩, ⟨48, true, (168291/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [49, 14, 84], ⟨125, true, (8969/20000)⟩⟩, ⟨.polynomial 73, [100, 99, 30], ⟨258, true, (359941/1000000)⟩⟩, ⟨.polynomial 74, [51, 13, 84], ⟨259, true, (11237/31250)⟩⟩, ⟨.polynomial 75, [38, 101, 31], ⟨278, true, (329279/1000000)⟩⟩, ⟨.polynomial 76, [102, 27, 30], ⟨289, true, (392439/1000000)⟩⟩, ⟨.polynomial 77, [41, 52, 90], ⟨349, true, (429433/1000000)⟩⟩, ⟨.polynomial 78, [40, 91, 86], ⟨489, true, (85169/250000)⟩⟩, ⟨.polynomial 79, [91, 45, 25], ⟨156, true, (162307/500000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (162307/500000)⟩, ⟨489, true, (85169/250000)⟩, ⟨349, true, (429433/1000000)⟩, ⟨289, true, (392439/1000000)⟩, ⟨278, true, (329279/1000000)⟩, ⟨259, true, (11237/31250)⟩, ⟨258, true, (359941/1000000)⟩, ⟨125, true, (8969/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [123, 63, 121, 17, 74], ⟨29, true, (111883/1000000)⟩⟩, ⟨.polynomial 2, [111, 108, 110, 8, 76], ⟨126, true, (769/5000)⟩⟩, ⟨.polynomial 3, [111, 7, 19, 109, 77], ⟨269, true, (164849/1000000)⟩⟩, ⟨.polynomial 6, [13, 106, 114, 107, 81], ⟨138, true, (27457/200000)⟩⟩, ⟨.polynomial 80, [115, 6, 13, 107, 82], ⟨389, true, (14699/125000)⟩⟩, ⟨.polynomial 10, [21, 104, 19, 109, 75], ⟨14, true, (42977/125000)⟩⟩, ⟨.polynomial 81, [22, 100, 119, 110, 89], ⟨139, true, (101233/500000)⟩⟩, ⟨.polynomial 11, [1, 99, 21, 102, 55], ⟨17, true, (162033/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (162033/1000000)⟩, ⟨139, true, (101233/500000)⟩, ⟨14, true, (42977/125000)⟩, ⟨389, true, (14699/125000)⟩, ⟨138, true, (27457/200000)⟩, ⟨269, true, (164849/1000000)⟩, ⟨126, true, (769/5000)⟩, ⟨29, true, (111883/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨17, true, (162033/1000000)⟩, ⟨139, true, (101233/500000)⟩, ⟨14, true, (42977/125000)⟩, ⟨389, true, (14699/125000)⟩, ⟨138, true, (27457/200000)⟩, ⟨269, true, (164849/1000000)⟩, ⟨126, true, (769/5000)⟩, ⟨29, true, (111883/1000000)⟩, ⟨156, true, (162307/500000)⟩, ⟨489, true, (85169/250000)⟩, ⟨289, true, (392439/1000000)⟩, ⟨278, true, (329279/1000000)⟩, ⟨258, true, (359941/1000000)⟩, ⟨125, true, (8969/20000)⟩, ⟨247, true, (357187/1000000)⟩, ⟨89, true, (409339/1000000)⟩, ⟨78, true, (176591/500000)⟩, ⟨58, true, (413163/1000000)⟩, ⟨48, true, (168291/500000)⟩, ⟨13, true, (343451/1000000)⟩, ⟨249, true, (14161/20000)⟩, ⟨25, true, (94073/500000)⟩, ⟨378, true, (50319/500000)⟩, ⟨137, true, (135619/500000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨37, true, (19799/50000)⟩, ⟨27, true, (78209/500000)⟩, ⟨368, true, (12051/125000)⟩, ⟨69, true, (35527/200000)⟩, ⟨469, true, (90403/250000)⟩, ⟨16, true, (157451/1000000)⟩, ⟨236, true, (12193/100000)⟩, ⟨478, true, (38669/250000)⟩, ⟨267, true, (20213/200000)⟩, ⟨347, true, (58571/250000)⟩, ⟨567, true, (25193/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨245, true, (48479/125000)⟩, ⟨379, true, (102149/1000000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 36, 41, 46, 48, 49, 50, 51, 52, 54, 56, 57, 61, 63, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [82, 65, 13, 68, 36], ⟨127, true, (59221/250000)⟩⟩, ⟨.polynomial 82, [78, 9, 74, 73, 45], ⟨146, true, (31891/125000)⟩⟩, ⟨.polynomial 83, [0, 67, 70, 10, 38], ⟨167, true, (8617/62500)⟩⟩, ⟨.polynomial 16, [10, 70, 88, 23, 59], ⟨129, true, (120073/1000000)⟩⟩, ⟨.polynomial 84, [89, 13, 19, 71, 60], ⟨189, true, (180471/1000000)⟩⟩, ⟨.polynomial 17, [25, 67, 15, 71, 46], ⟨279, true, (14723/100000)⟩⟩, ⟨.polynomial 23, [84, 6, 78, 31, 83, 92, 50], ⟨47, true, (213489/1000000)⟩⟩, ⟨.polynomial 85, [84, 91, 5, 95, 80, 25, 61], ⟨346, true, (14829/100000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (14829/100000)⟩, ⟨47, true, (213489/1000000)⟩, ⟨279, true, (14723/100000)⟩, ⟨189, true, (180471/1000000)⟩, ⟨129, true, (120073/1000000)⟩, ⟨167, true, (8617/62500)⟩, ⟨146, true, (31891/125000)⟩, ⟨127, true, (59221/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [83, 92, 16, 96, 81, 25, 62], ⟨356, true, (156777/1000000)⟩⟩, ⟨.polynomial 87, [82, 21, 36, 22, 13, 89, 60], ⟨168, true, (29707/250000)⟩⟩, ⟨.polynomial 27, [97, 14, 94, 87, 28, 83, 70], ⟨468, true, (7629/50000)⟩⟩, ⟨.polynomial 30, [49, 84, 91, 88, 92, 86, 61], ⟨456, true, (53841/250000)⟩⟩, ⟨.polynomial 31, [93, 35, 45, 89, 26, 85, 62], ⟨467, true, (909/5000)⟩⟩, ⟨.polynomial 88, [2, 14, 22, 86, 42, 17, 50], ⟨689, true, (155643/1000000)⟩⟩, ⟨.polynomial 32, [81, 45, 10, 6, 34, 87, 62], ⟨369, true, (134253/1000000)⟩⟩, ⟨.polynomial 89, [101, 24, 31, 84, 32, 81, 71], ⟨578, true, (63679/500000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (63679/500000)⟩, ⟨369, true, (134253/1000000)⟩, ⟨689, true, (155643/1000000)⟩, ⟨467, true, (909/5000)⟩, ⟨456, true, (53841/250000)⟩, ⟨468, true, (7629/50000)⟩, ⟨168, true, (29707/250000)⟩, ⟨356, true, (156777/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [110, 24, 18, 96, 109, 4, 64], ⟨56, true, (8133/50000)⟩⟩, ⟨.polynomial 35, [111, 81, 37, 103, 24, 88, 73], ⟨257, true, (126427/1000000)⟩⟩, ⟨.polynomial 36, [109, 83, 95, 104, 37, 89, 75], ⟨357, true, (170023/1000000)⟩⟩, ⟨.polynomial 39, [101, 81, 86, 30, 15, 51, 66], ⟨178, true, (184109/1000000)⟩⟩, ⟨.polynomial 91, [111, 83, 22, 59, 39, 86, 57], ⟨79, true, (147731/1000000)⟩⟩, ⟨.polynomial 41, [98, 83, 25, 87, 97, 84, 64], ⟨379, true, (103651/1000000)⟩⟩, ⟨.polynomial 42, [109, 106, 11], ⟨48, true, (16929/50000)⟩⟩, ⟨.polynomial 43, [16, 2, 89], ⟨49, true, (22711/50000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (22711/50000)⟩, ⟨48, true, (16929/50000)⟩, ⟨379, true, (103651/1000000)⟩, ⟨79, true, (147731/1000000)⟩, ⟨178, true, (184109/1000000)⟩, ⟨357, true, (170023/1000000)⟩, ⟨257, true, (126427/1000000)⟩, ⟨56, true, (8133/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [110, 24, 89], ⟨15, true, (348033/1000000)⟩⟩, ⟨.polynomial 45, [111, 4, 89], ⟨59, true, (333731/1000000)⟩⟩, ⟨.polynomial 92, [56, 110, 16], ⟨18, true, (369279/1000000)⟩⟩, ⟨.polynomial 46, [111, 55, 13], ⟨89, true, (213139/500000)⟩⟩, ⟨.polynomial 93, [59, 108, 19], ⟨235, true, (371707/1000000)⟩⟩, ⟨.polynomial 47, [60, 34, 14], ⟨239, true, (52629/125000)⟩⟩, ⟨.polynomial 48, [111, 110, 18], ⟨245, true, (100341/250000)⟩⟩, ⟨.polynomial 49, [13, 30, 96], ⟨125, true, (456311/1000000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (456311/1000000)⟩, ⟨245, true, (100341/250000)⟩, ⟨239, true, (52629/125000)⟩, ⟨235, true, (371707/1000000)⟩, ⟨89, true, (213139/500000)⟩, ⟨18, true, (369279/1000000)⟩, ⟨59, true, (333731/1000000)⟩, ⟨15, true, (348033/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [14, 26, 96], ⟨259, true, (366657/1000000)⟩⟩, ⟨.polynomial 53, [112, 38, 19], ⟨289, true, (103373/250000)⟩⟩, ⟨.polynomial 54, [68, 12, 100], ⟨349, true, (86187/200000)⟩⟩, ⟨.polynomial 94, [16, 58, 100], ⟨135, true, (534261/1000000)⟩⟩, ⟨.polynomial 95, [101, 71, 33], ⟨156, true, (82911/250000)⟩⟩, ⟨.polynomial 56, [102, 21, 17], ⟨158, true, (404467/1000000)⟩⟩, ⟨.polynomial 96, [9, 87], ⟨234, true, (152859/1000000)⟩⟩, ⟨.polynomial 59, [14], ⟨13, true, (348033/1000000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (348033/1000000)⟩, ⟨234, true, (152859/1000000)⟩, ⟨158, true, (404467/1000000)⟩, ⟨156, true, (82911/250000)⟩, ⟨135, true, (534261/1000000)⟩, ⟨349, true, (86187/200000)⟩, ⟨289, true, (103373/250000)⟩, ⟨259, true, (366657/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [101, 32, 127, 129, 126, 21, 111], ⟨567, true, (25417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [101, 114, 71, 130, 20, 19, 104], ⟨679, true, (103253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 115, 72, 131, 14, 45, 37], ⟨689, true, (169949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [102, 28, 71, 132, 20, 119, 52], ⟨468, true, (160689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [99, 108, 23, 130, 136, 124, 49], ⟨267, true, (25781/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [100, 109, 24, 131, 22, 115, 54], ⟨478, true, (32501/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [99, 3, 74, 130, 141, 129, 16], ⟨236, true, (25561/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [98, 38, 127, 0, 73, 72, 133], ⟨67, true, (17953/125000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (17953/125000)⟩, ⟨236, true, (25561/200000)⟩, ⟨478, true, (32501/200000)⟩, ⟨267, true, (25781/250000)⟩, ⟨468, true, (160689/1000000)⟩, ⟨689, true, (169949/1000000)⟩, ⟨679, true, (103253/1000000)⟩, ⟨567, true, (25417/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨67, true, (17953/125000)⟩, ⟨236, true, (25561/200000)⟩, ⟨478, true, (32501/200000)⟩, ⟨267, true, (25781/250000)⟩, ⟨468, true, (160689/1000000)⟩, ⟨679, true, (103253/1000000)⟩, ⟨567, true, (25417/250000)⟩, ⟨13, true, (348033/1000000)⟩, ⟨234, true, (152859/1000000)⟩, ⟨158, true, (404467/1000000)⟩, ⟨156, true, (82911/250000)⟩, ⟨135, true, (534261/1000000)⟩, ⟨349, true, (86187/200000)⟩, ⟨289, true, (103373/250000)⟩, ⟨259, true, (366657/1000000)⟩, ⟨125, true, (456311/1000000)⟩, ⟨245, true, (100341/250000)⟩, ⟨18, true, (369279/1000000)⟩, ⟨59, true, (333731/1000000)⟩, ⟨15, true, (348033/1000000)⟩, ⟨49, true, (22711/50000)⟩, ⟨379, true, (103651/1000000)⟩, ⟨178, true, (184109/1000000)⟩, ⟨357, true, (170023/1000000)⟩, ⟨257, true, (126427/1000000)⟩, ⟨56, true, (8133/50000)⟩, ⟨578, true, (63679/500000)⟩, ⟨369, true, (134253/1000000)⟩, ⟨467, true, (909/5000)⟩, ⟨456, true, (53841/250000)⟩, ⟨168, true, (29707/250000)⟩, ⟨189, true, (180471/1000000)⟩, ⟨129, true, (120073/1000000)⟩, ⟨146, true, (31891/125000)⟩, ⟨14, true, (42977/125000)⟩, ⟨389, true, (14699/125000)⟩, ⟨138, true, (27457/200000)⟩, ⟨126, true, (769/5000)⟩, ⟨29, true, (111883/1000000)⟩, ⟨278, true, (329279/1000000)⟩, ⟨258, true, (359941/1000000)⟩, ⟨249, true, (14161/20000)⟩, ⟨25, true, (94073/500000)⟩, ⟨378, true, (50319/500000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 35, 36, 38, 43, 44, 46, 50, 51, 52, 54, 55, 59, 60, 68, 69, 70, 72, 82, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [58, 80, 37, 1, 40, 81, 9], ⟨568, true, (190929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 81, 38, 2, 40, 44, 23], ⟨678, true, (7451/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 82, 39, 3, 15, 37, 33], ⟨689, true, (171463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [60, 32, 89, 90, 102, 37, 22], ⟨16, true, (85553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 33, 90, 91, 42, 24, 22], ⟨69, true, (49749/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [62, 34, 91, 92, 93, 20], ⟨126, true, (77507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 35, 92, 93, 47, 20], ⟨269, true, (165941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 40, 1, 94, 96, 89, 43], ⟨368, true, (48849/500000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (48849/500000)⟩, ⟨269, true, (165941/1000000)⟩, ⟨126, true, (77507/500000)⟩, ⟨69, true, (49749/250000)⟩, ⟨16, true, (85553/500000)⟩, ⟨689, true, (171463/1000000)⟩, ⟨678, true, (7451/50000)⟩, ⟨568, true, (190929/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [52, 36, 11, 95, 40, 83, 79], ⟨169, true, (66491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [55, 82, 85, 87, 109, 51, 108], ⟨27, true, (159861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 83, 86, 88, 107, 106, 17], ⟨37, true, (411309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [57, 84, 87, 89, 99, 26], ⟨127, true, (238753/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [58, 85, 88, 90, 95, 23], ⟨137, true, (271873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [63, 84, 87, 89, 95, 49, 48], ⟨378, true, (107159/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [63, 84, 88, 16, 55, 27], ⟨279, true, (150047/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [63, 85, 87, 41, 34, 32, 106], ⟨17, true, (164931/1000000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (164931/1000000)⟩, ⟨279, true, (150047/1000000)⟩, ⟨378, true, (107159/1000000)⟩, ⟨137, true, (271873/1000000)⟩, ⟨127, true, (238753/1000000)⟩, ⟨37, true, (411309/1000000)⟩, ⟨27, true, (159861/1000000)⟩, ⟨169, true, (66491/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [64, 86, 88, 42, 26, 46, 7], ⟨167, true, (18783/125000)⟩⟩, ⟨.polynomial 62, [20, 22], ⟨249, true, (713227/1000000)⟩⟩, ⟨.polynomial 63, [113, 14, 98], ⟨13, true, (178553/500000)⟩⟩, ⟨.polynomial 64, [112, 109, 23], ⟨48, true, (346689/1000000)⟩⟩, ⟨.polynomial 65, [112, 4, 93], ⟨15, true, (350931/1000000)⟩⟩, ⟨.polynomial 66, [46, 111, 20], ⟨58, true, (446589/1000000)⟩⟩, ⟨.polynomial 67, [22, 112, 20], ⟨78, true, (96411/250000)⟩⟩, ⟨.polynomial 68, [113, 18, 20], ⟨89, true, (463459/1000000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (463459/1000000)⟩, ⟨78, true, (96411/250000)⟩, ⟨58, true, (446589/1000000)⟩, ⟨15, true, (350931/1000000)⟩, ⟨48, true, (346689/1000000)⟩, ⟨13, true, (178553/500000)⟩, ⟨249, true, (713227/1000000)⟩, ⟨167, true, (18783/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [25, 18, 104], ⟨123, true, (375819/1000000)⟩⟩, ⟨.polynomial 70, [26, 18, 52], ⟨239, true, (427999/1000000)⟩⟩, ⟨.polynomial 71, [113, 29, 54], ⟨247, true, (94481/250000)⟩⟩, ⟨.polynomial 97, [82, 0, 101], ⟨279, false, (405571/1000000)⟩⟩, ⟨.polynomial 72, [52, 16, 101], ⟨125, true, (22909/50000)⟩⟩, ⟨.polynomial 73, [115, 114, 28], ⟨258, true, (376929/1000000)⟩⟩, ⟨.polynomial 74, [54, 15, 102], ⟨259, true, (184737/500000)⟩⟩, ⟨.polynomial 75, [34, 116, 29], ⟨278, true, (43143/125000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (43143/125000)⟩, ⟨259, true, (184737/500000)⟩, ⟨258, true, (376929/1000000)⟩, ⟨125, true, (22909/50000)⟩, ⟨279, false, (405571/1000000)⟩, ⟨247, true, (94481/250000)⟩, ⟨239, true, (427999/1000000)⟩, ⟨123, true, (375819/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨278, true, (43143/125000)⟩, ⟨259, true, (184737/500000)⟩, ⟨258, true, (376929/1000000)⟩, ⟨125, true, (22909/50000)⟩, ⟨279, false, (405571/1000000)⟩, ⟨247, true, (94481/250000)⟩, ⟨239, true, (427999/1000000)⟩, ⟨123, true, (375819/1000000)⟩, ⟨89, true, (463459/1000000)⟩, ⟨78, true, (96411/250000)⟩, ⟨58, true, (446589/1000000)⟩, ⟨15, true, (350931/1000000)⟩, ⟨48, true, (346689/1000000)⟩, ⟨13, true, (178553/500000)⟩, ⟨249, true, (713227/1000000)⟩, ⟨167, true, (18783/125000)⟩, ⟨378, true, (107159/1000000)⟩, ⟨137, true, (271873/1000000)⟩, ⟨37, true, (411309/1000000)⟩, ⟨27, true, (159861/1000000)⟩, ⟨368, true, (48849/500000)⟩, ⟨269, true, (165941/1000000)⟩, ⟨69, true, (49749/250000)⟩, ⟨16, true, (85553/500000)⟩, ⟨689, true, (171463/1000000)⟩, ⟨236, true, (25561/200000)⟩, ⟨478, true, (32501/200000)⟩, ⟨267, true, (25781/250000)⟩, ⟨679, true, (103253/1000000)⟩, ⟨567, true, (25417/250000)⟩, ⟨234, true, (152859/1000000)⟩, ⟨349, true, (86187/200000)⟩, ⟨245, true, (100341/250000)⟩, ⟨49, true, (22711/50000)⟩, ⟨379, true, (103651/1000000)⟩, ⟨357, true, (170023/1000000)⟩, ⟨129, true, (120073/1000000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 24, 25, 27, 28, 29, 33, 34, 35, 37, 38, 40, 44, 48, 52, 53, 55, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [78, 21, 24], ⟨289, true, (107601/250000)⟩⟩, ⟨.polynomial 98, [36, 18, 67], ⟨135, true, (33431/62500)⟩⟩, ⟨.polynomial 78, [28, 69, 65], ⟨489, true, (69701/200000)⟩⟩, ⟨.polynomial 79, [69, 32, 18], ⟨156, true, (86233/250000)⟩⟩, ⟨.polynomial 99, [33, 69, 32], ⟨569, true, (297921/1000000)⟩⟩, ⟨.polynomial 100, [98, 8, 97, 37, 54], ⟨25, true, (188431/1000000)⟩⟩, ⟨.polynomial 1, [99, 42, 98, 20, 55], ⟨29, true, (113897/1000000)⟩⟩, ⟨.polynomial 3, [87, 8, 21, 86, 57], ⟨269, true, (20897/125000)⟩⟩]
def state25 : List Endpoint := [⟨269, true, (20897/125000)⟩, ⟨29, true, (113897/1000000)⟩, ⟨25, true, (188431/1000000)⟩, ⟨569, true, (297921/1000000)⟩, ⟨156, true, (86233/250000)⟩, ⟨489, true, (69701/200000)⟩, ⟨135, true, (33431/62500)⟩, ⟨289, true, (107601/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [15, 83, 90, 84, 61], ⟨138, true, (34691/250000)⟩⟩, ⟨.polynomial 80, [91, 40, 15, 84, 62], ⟨389, true, (121033/1000000)⟩⟩, ⟨.polynomial 101, [40, 7, 24, 85, 56], ⟨248, true, (36269/250000)⟩⟩, ⟨.polynomial 10, [24, 83, 22, 87, 56], ⟨14, true, (8937/25000)⟩⟩, ⟨.polynomial 11, [0, 78, 23, 81, 51], ⟨17, true, (21059/125000)⟩⟩, ⟨.polynomial 13, [94, 79, 16, 82, 52], ⟨127, true, (119599/500000)⟩⟩, ⟨.polynomial 82, [90, 10, 87, 86, 59], ⟨146, true, (67311/250000)⟩⟩, ⟨.polynomial 14, [91, 81, 13, 84, 54], ⟨137, true, (34003/125000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (34003/125000)⟩, ⟨146, true, (67311/250000)⟩, ⟨127, true, (119599/500000)⟩, ⟨17, true, (21059/125000)⟩, ⟨14, true, (8937/25000)⟩, ⟨248, true, (36269/250000)⟩, ⟨389, true, (121033/1000000)⟩, ⟨138, true, (34691/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 102, [21, 79, 16, 83, 20], ⟨478, true, (41451/250000)⟩⟩, ⟨.polynomial 16, [10, 85, 101, 31, 74], ⟨129, true, (121363/1000000)⟩⟩, ⟨.polynomial 84, [102, 15, 26, 86, 75], ⟨189, true, (200051/1000000)⟩⟩, ⟨.polynomial 17, [33, 82, 18, 86, 61], ⟨279, true, (76501/500000)⟩⟩, ⟨.polynomial 23, [97, 7, 92, 38, 96, 105, 65], ⟨47, true, (54819/250000)⟩⟩, ⟨.polynomial 85, [97, 104, 6, 108, 94, 33, 76], ⟨346, true, (151281/1000000)⟩⟩, ⟨.polynomial 86, [20, 105, 18, 109, 95, 32, 77], ⟨356, true, (163823/1000000)⟩⟩, ⟨.polynomial 87, [96, 25, 43, 26, 14, 102, 75], ⟨168, true, (123139/1000000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (123139/1000000)⟩, ⟨356, true, (163823/1000000)⟩, ⟨346, true, (151281/1000000)⟩, ⟨47, true, (54819/250000)⟩, ⟨279, true, (76501/500000)⟩, ⟨189, true, (200051/1000000)⟩, ⟨129, true, (121363/1000000)⟩, ⟨478, true, (41451/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 103, [96, 115, 35, 104, 12, 103, 83], ⟨126, true, (157147/1000000)⟩⟩, ⟨.polynomial 30, [57, 98, 104, 101, 105, 23, 76], ⟨456, true, (27217/125000)⟩⟩, ⟨.polynomial 31, [106, 10, 53, 102, 31, 99, 77], ⟨467, true, (186733/1000000)⟩⟩, ⟨.polynomial 32, [95, 52, 9, 5, 41, 100, 76], ⟨369, true, (27461/200000)⟩⟩, ⟨.polynomial 104, [17, 0, 25, 53, 42, 48, 75], ⟨346, true, (76521/500000)⟩⟩, ⟨.polynomial 89, [114, 26, 38, 99, 39, 96, 86], ⟨578, true, (135839/1000000)⟩⟩, ⟨.polynomial 34, [123, 25, 63, 109, 23, 4, 78], ⟨56, true, (171321/1000000)⟩⟩, ⟨.polynomial 35, [124, 96, 45, 116, 24, 102, 88], ⟨257, true, (25451/200000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (25451/200000)⟩, ⟨56, true, (171321/1000000)⟩, ⟨578, true, (135839/1000000)⟩, ⟨346, true, (76521/500000)⟩, ⟨369, true, (27461/200000)⟩, ⟨467, true, (186733/1000000)⟩, ⟨456, true, (27217/125000)⟩, ⟨126, true, (157147/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [122, 98, 108, 117, 45, 103, 90], ⟨357, true, (17171/100000)⟩⟩, ⟨.polynomial 105, [21, 96, 101, 42, 117, 16, 90], ⟨178, true, (193301/1000000)⟩⟩, ⟨.polynomial 91, [124, 98, 22, 68, 47, 101, 74], ⟨79, true, (152173/1000000)⟩⟩, ⟨.polynomial 41, [111, 98, 26, 102, 110, 99, 79], ⟨379, true, (51917/500000)⟩⟩, ⟨.polynomial 43, [15, 1, 103], ⟨49, true, (464449/1000000)⟩⟩, ⟨.polynomial 44, [122, 24, 103], ⟨15, true, (44309/125000)⟩⟩, ⟨.polynomial 45, [123, 3, 103], ⟨59, true, (338173/1000000)⟩⟩, ⟨.polynomial 93, [64, 118, 16], ⟨235, true, (96157/250000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (96157/250000)⟩, ⟨59, true, (338173/1000000)⟩, ⟨15, true, (44309/125000)⟩, ⟨49, true, (464449/1000000)⟩, ⟨379, true, (51917/500000)⟩, ⟨79, true, (152173/1000000)⟩, ⟨178, true, (193301/1000000)⟩, ⟨357, true, (17171/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [65, 32, 12], ⟨239, true, (216143/500000)⟩⟩, ⟨.polynomial 48, [121, 120, 15], ⟨245, true, (50467/125000)⟩⟩, ⟨.polynomial 106, [122, 69, 15], ⟨247, true, (382857/1000000)⟩⟩, ⟨.polynomial 49, [11, 29, 109], ⟨125, true, (459453/1000000)⟩⟩, ⟨.polynomial 51, [12, 24, 109], ⟨259, true, (373257/1000000)⟩⟩, ⟨.polynomial 53, [123, 37, 69], ⟨289, true, (431639/1000000)⟩⟩, ⟨.polynomial 54, [84, 10, 113], ⟨349, true, (215559/500000)⟩⟩, ⟨.polynomial 94, [14, 31, 113], ⟨135, true, (268367/500000)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (268367/500000)⟩, ⟨349, true, (215559/500000)⟩, ⟨289, true, (431639/1000000)⟩, ⟨259, true, (373257/1000000)⟩, ⟨125, true, (459453/1000000)⟩, ⟨247, true, (382857/1000000)⟩, ⟨245, true, (50467/125000)⟩, ⟨239, true, (216143/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨135, true, (268367/500000)⟩, ⟨349, true, (215559/500000)⟩, ⟨289, true, (431639/1000000)⟩, ⟨259, true, (373257/1000000)⟩, ⟨125, true, (459453/1000000)⟩, ⟨247, true, (382857/1000000)⟩, ⟨245, true, (50467/125000)⟩, ⟨239, true, (216143/500000)⟩, ⟨235, true, (96157/250000)⟩, ⟨59, true, (338173/1000000)⟩, ⟨15, true, (44309/125000)⟩, ⟨49, true, (464449/1000000)⟩, ⟨379, true, (51917/500000)⟩, ⟨79, true, (152173/1000000)⟩, ⟨178, true, (193301/1000000)⟩, ⟨357, true, (17171/100000)⟩, ⟨257, true, (25451/200000)⟩, ⟨56, true, (171321/1000000)⟩, ⟨578, true, (135839/1000000)⟩, ⟨346, true, (76521/500000)⟩, ⟨369, true, (27461/200000)⟩, ⟨467, true, (186733/1000000)⟩, ⟨456, true, (27217/125000)⟩, ⟨126, true, (157147/1000000)⟩, ⟨168, true, (123139/1000000)⟩, ⟨356, true, (163823/1000000)⟩, ⟨279, true, (76501/500000)⟩, ⟨189, true, (200051/1000000)⟩, ⟨129, true, (121363/1000000)⟩, ⟨478, true, (41451/250000)⟩, ⟨146, true, (67311/250000)⟩, ⟨14, true, (8937/25000)⟩, ⟨248, true, (36269/250000)⟩, ⟨389, true, (121033/1000000)⟩, ⟨138, true, (34691/250000)⟩, ⟨269, true, (20897/125000)⟩, ⟨29, true, (113897/1000000)⟩, ⟨25, true, (188431/1000000)⟩, ⟨156, true, (86233/250000)⟩, ⟨258, true, (376929/1000000)⟩, ⟨89, true, (463459/1000000)⟩, ⟨78, true, (96411/250000)⟩, ⟨48, true, (346689/1000000)⟩, ⟨13, true, (178553/500000)⟩, ⟨249, true, (713227/1000000)⟩, ⟨378, true, (107159/1000000)⟩, ⟨37, true, (411309/1000000)⟩, ⟨27, true, (159861/1000000)⟩, ⟨69, true, (49749/250000)⟩, ⟨16, true, (85553/500000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 36, 37, 38, 39, 40, 41, 42, 44, 50, 56, 57, 60, 61, 62, 64, 66, 67, 70, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [29, 80, 76], ⟨489, true, (87951/250000)⟩⟩, ⟨.polynomial 56, [80, 19, 15], ⟨158, true, (21107/50000)⟩⟩, ⟨.polynomial 96, [10, 65], ⟨234, true, (39543/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 22, 102, 104, 101, 18, 87], ⟨567, true, (50929/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [78, 90, 53, 105, 45, 49, 18], ⟨678, true, (158539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [79, 91, 54, 106, 18, 17, 82], ⟨679, true, (52073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 92, 55, 107, 46, 39, 33], ⟨689, true, (180419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 27, 55, 108, 49, 95, 6], ⟨468, true, (164191/1000000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (164191/1000000)⟩, ⟨689, true, (180419/1000000)⟩, ⟨679, true, (52073/500000)⟩, ⟨678, true, (158539/1000000)⟩, ⟨567, true, (50929/500000)⟩, ⟨234, true, (39543/250000)⟩, ⟨158, true, (21107/50000)⟩, ⟨489, true, (87951/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [77, 86, 21, 106, 112, 100, 43], ⟨267, true, (25863/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 2, 57, 105, 116, 104, 16], ⟨236, true, (128999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [75, 35, 102, 0, 57, 56, 108], ⟨67, true, (7343/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [75, 97, 34, 1, 50, 98, 9], ⟨568, true, (197341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 34, 104, 105, 117, 43, 22], ⟨16, true, (17421/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [76, 35, 105, 106, 49, 24, 22], ⟨69, true, (101327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 36, 106, 107, 58, 17], ⟨269, true, (2097/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 45, 38, 108, 110, 103, 49], ⟨368, true, (19571/200000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (19571/200000)⟩, ⟨269, true, (2097/12500)⟩, ⟨69, true, (101327/500000)⟩, ⟨16, true, (17421/100000)⟩, ⟨568, true, (197341/1000000)⟩, ⟨67, true, (7343/50000)⟩, ⟨236, true, (128999/1000000)⟩, ⟨267, true, (25863/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [66, 37, 7, 109, 44, 97, 93], ⟨169, true, (16713/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [78, 97, 43, 22, 49, 16], ⟨478, true, (84531/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [70, 97, 100, 102, 124, 55, 123], ⟨27, true, (159929/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 98, 101, 103, 122, 121, 62], ⟨37, true, (208033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [72, 99, 102, 104, 51, 30], ⟨17, true, (84657/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [73, 100, 103, 105, 115, 25], ⟨127, true, (479/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [74, 101, 104, 106, 111, 22], ⟨137, true, (272461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [79, 100, 103, 105, 111, 57, 56], ⟨378, true, (108171/1000000)⟩⟩]
def state33 : List Endpoint := [⟨378, true, (108171/1000000)⟩, ⟨137, true, (272461/1000000)⟩, ⟨127, true, (479/2000)⟩, ⟨17, true, (84657/500000)⟩, ⟨37, true, (208033/500000)⟩, ⟨27, true, (159929/1000000)⟩, ⟨478, true, (84531/500000)⟩, ⟨169, true, (16713/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨378, true, (108171/1000000)⟩, ⟨137, true, (272461/1000000)⟩, ⟨127, true, (479/2000)⟩, ⟨17, true, (84657/500000)⟩, ⟨37, true, (208033/500000)⟩, ⟨27, true, (159929/1000000)⟩, ⟨478, true, (84531/500000)⟩, ⟨169, true, (16713/125000)⟩, ⟨368, true, (19571/200000)⟩, ⟨269, true, (2097/12500)⟩, ⟨69, true, (101327/500000)⟩, ⟨16, true, (17421/100000)⟩, ⟨568, true, (197341/1000000)⟩, ⟨67, true, (7343/50000)⟩, ⟨236, true, (128999/1000000)⟩, ⟨267, true, (25863/250000)⟩, ⟨468, true, (164191/1000000)⟩, ⟨689, true, (180419/1000000)⟩, ⟨679, true, (52073/500000)⟩, ⟨678, true, (158539/1000000)⟩, ⟨567, true, (50929/500000)⟩, ⟨234, true, (39543/250000)⟩, ⟨349, true, (215559/500000)⟩, ⟨289, true, (431639/1000000)⟩, ⟨245, true, (50467/125000)⟩, ⟨379, true, (51917/500000)⟩, ⟨357, true, (17171/100000)⟩, ⟨257, true, (25451/200000)⟩, ⟨56, true, (171321/1000000)⟩, ⟨578, true, (135839/1000000)⟩, ⟨346, true, (76521/500000)⟩, ⟨369, true, (27461/200000)⟩, ⟨467, true, (186733/1000000)⟩, ⟨126, true, (157147/1000000)⟩, ⟨168, true, (123139/1000000)⟩, ⟨129, true, (121363/1000000)⟩, ⟨156, true, (86233/250000)⟩, ⟨249, true, (713227/1000000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 30, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 52, 62, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [43, 64, 68, 6, 37, 23], ⟨279, true, (153167/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [43, 65, 67, 30, 37, 35, 8], ⟨167, true, (31051/200000)⟩⟩, ⟨.polynomial 62, [17, 20], ⟨249, true, (44653/62500)⟩⟩, ⟨.polynomial 63, [91, 14, 77], ⟨13, true, (36021/100000)⟩⟩, ⟨.polynomial 64, [90, 87, 20], ⟨48, true, (350191/1000000)⟩⟩, ⟨.polynomial 65, [90, 8, 72], ⟨15, true, (177657/500000)⟩⟩, ⟨.polynomial 66, [34, 89, 18], ⟨58, true, (230831/500000)⟩⟩, ⟨.polynomial 67, [20, 90, 26], ⟨78, true, (398399/1000000)⟩⟩]
def state34 : List Endpoint := [⟨78, true, (398399/1000000)⟩, ⟨58, true, (230831/500000)⟩, ⟨15, true, (177657/500000)⟩, ⟨48, true, (350191/1000000)⟩, ⟨13, true, (36021/100000)⟩, ⟨249, true, (44653/62500)⟩, ⟨167, true, (31051/200000)⟩, ⟨279, true, (153167/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [91, 18, 25], ⟨89, true, (476073/1000000)⟩⟩, ⟨.polynomial 69, [23, 42, 83], ⟨123, true, (189573/500000)⟩⟩, ⟨.polynomial 70, [24, 19, 41], ⟨239, true, (27129/62500)⟩⟩, ⟨.polynomial 71, [91, 26, 43], ⟨247, true, (76637/200000)⟩⟩, ⟨.polynomial 97, [61, 0, 80], ⟨279, false, (40031/100000)⟩⟩, ⟨.polynomial 72, [40, 15, 80], ⟨125, true, (91951/200000)⟩⟩, ⟨.polynomial 73, [93, 92, 26], ⟨258, true, (383341/1000000)⟩⟩, ⟨.polynomial 74, [42, 14, 81], ⟨259, true, (186711/500000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (186711/500000)⟩, ⟨258, true, (383341/1000000)⟩, ⟨125, true, (91951/200000)⟩, ⟨279, false, (40031/100000)⟩, ⟨247, true, (76637/200000)⟩, ⟨239, true, (27129/62500)⟩, ⟨123, true, (189573/500000)⟩, ⟨89, true, (476073/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [31, 94, 35], ⟨278, true, (354991/1000000)⟩⟩, ⟨.polynomial 76, [95, 26, 34], ⟨289, true, (441179/1000000)⟩⟩, ⟨.polynomial 98, [44, 19, 85], ⟨135, true, (537171/1000000)⟩⟩, ⟨.polynomial 78, [25, 87, 83], ⟨489, true, (177531/500000)⟩⟩, ⟨.polynomial 79, [87, 40, 18], ⟨156, true, (350113/1000000)⟩⟩, ⟨.polynomial 100, [114, 7, 113, 45, 71], ⟨25, true, (2956/15625)⟩⟩, ⟨.polynomial 1, [115, 57, 114, 19, 72], ⟨29, true, (114437/1000000)⟩⟩, ⟨.polynomial 3, [103, 7, 20, 102, 74], ⟨269, true, (83987/500000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (83987/500000)⟩, ⟨29, true, (114437/1000000)⟩, ⟨25, true, (2956/15625)⟩, ⟨156, true, (350113/1000000)⟩, ⟨489, true, (177531/500000)⟩, ⟨135, true, (537171/1000000)⟩, ⟨289, true, (441179/1000000)⟩, ⟨278, true, (354991/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 6, [14, 99, 106, 100, 78], ⟨138, true, (4351/31250)⟩⟩, ⟨.polynomial 80, [107, 47, 14, 100, 79], ⟨389, true, (121913/1000000)⟩⟩, ⟨.polynomial 107, [103, 1, 101, 7, 67], ⟨358, true, (46569/500000)⟩⟩, ⟨.polynomial 101, [48, 7, 24, 102, 74], ⟨248, true, (74359/500000)⟩⟩, ⟨.polynomial 10, [24, 101, 22, 104, 74], ⟨14, true, (361513/1000000)⟩⟩, ⟨.polynomial 11, [0, 96, 23, 99, 69], ⟨17, true, (170473/1000000)⟩⟩, ⟨.polynomial 13, [111, 97, 16, 100, 70], ⟨127, true, (59893/250000)⟩⟩, ⟨.polynomial 82, [107, 10, 105, 104, 77], ⟨146, true, (272843/1000000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (272843/1000000)⟩, ⟨127, true, (59893/250000)⟩, ⟨17, true, (170473/1000000)⟩, ⟨14, true, (361513/1000000)⟩, ⟨248, true, (74359/500000)⟩, ⟨358, true, (46569/500000)⟩, ⟨389, true, (121913/1000000)⟩, ⟨138, true, (4351/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 14, [108, 99, 13, 102, 72], ⟨137, true, (54513/200000)⟩⟩, ⟨.polynomial 102, [21, 97, 16, 101, 20], ⟨478, true, (171493/1000000)⟩⟩, ⟨.polynomial 16, [11, 103, 118, 31, 92], ⟨129, true, (12169/100000)⟩⟩, ⟨.polynomial 84, [119, 15, 26, 104, 93], ⟨189, true, (205159/1000000)⟩⟩, ⟨.polynomial 17, [33, 100, 18, 104, 79], ⟨279, true, (154607/1000000)⟩⟩, ⟨.polynomial 23, [114, 7, 110, 41, 113, 122, 83], ⟨47, true, (13817/62500)⟩⟩, ⟨.polynomial 86, [19, 121, 17, 125, 112, 31, 94], ⟨356, true, (33321/200000)⟩⟩, ⟨.polynomial 87, [113, 24, 47, 25, 14, 118, 92], ⟨168, true, (124289/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (124289/1000000)⟩, ⟨356, true, (33321/200000)⟩, ⟨47, true, (13817/62500)⟩, ⟨279, true, (154607/1000000)⟩, ⟨189, true, (205159/1000000)⟩, ⟨129, true, (12169/100000)⟩, ⟨478, true, (171493/1000000)⟩, ⟨137, true, (54513/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨168, true, (124289/1000000)⟩, ⟨356, true, (33321/200000)⟩, ⟨47, true, (13817/62500)⟩, ⟨279, true, (154607/1000000)⟩, ⟨189, true, (205159/1000000)⟩, ⟨129, true, (12169/100000)⟩, ⟨478, true, (171493/1000000)⟩, ⟨137, true, (54513/200000)⟩, ⟨146, true, (272843/1000000)⟩, ⟨127, true, (59893/250000)⟩, ⟨17, true, (170473/1000000)⟩, ⟨14, true, (361513/1000000)⟩, ⟨248, true, (74359/500000)⟩, ⟨358, true, (46569/500000)⟩, ⟨389, true, (121913/1000000)⟩, ⟨138, true, (4351/31250)⟩, ⟨269, true, (83987/500000)⟩, ⟨29, true, (114437/1000000)⟩, ⟨25, true, (2956/15625)⟩, ⟨156, true, (350113/1000000)⟩, ⟨489, true, (177531/500000)⟩, ⟨135, true, (537171/1000000)⟩, ⟨258, true, (383341/1000000)⟩, ⟨247, true, (76637/200000)⟩, ⟨89, true, (476073/1000000)⟩, ⟨78, true, (398399/1000000)⟩, ⟨58, true, (230831/500000)⟩, ⟨15, true, (177657/500000)⟩, ⟨48, true, (350191/1000000)⟩, ⟨13, true, (36021/100000)⟩, ⟨249, true, (44653/62500)⟩, ⟨378, true, (108171/1000000)⟩, ⟨37, true, (208033/500000)⟩, ⟨27, true, (159929/1000000)⟩, ⟨368, true, (19571/200000)⟩, ⟨69, true, (101327/500000)⟩, ⟨16, true, (17421/100000)⟩, ⟨236, true, (128999/1000000)⟩, ⟨267, true, (25863/250000)⟩, ⟨689, true, (180419/1000000)⟩, ⟨245, true, (50467/125000)⟩, ⟨379, true, (51917/500000)⟩, ⟨346, true, (76521/500000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 28, 31, 32, 33, 34, 35, 36, 37, 40, 44, 45, 48, 50, 51, 54, 55, 57, 64, 65, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 103, [78, 96, 27, 85, 11, 84, 65], ⟨126, true, (158487/1000000)⟩⟩, ⟨.polynomial 30, [41, 80, 85, 82, 86, 22, 58], ⟨456, true, (218391/1000000)⟩⟩, ⟨.polynomial 31, [87, 9, 40, 83, 25, 81, 59], ⟨467, true, (187853/1000000)⟩⟩, ⟨.polynomial 32, [77, 40, 8, 45, 33, 82, 58], ⟨369, true, (34529/250000)⟩⟩, ⟨.polynomial 104, [16, 0, 24, 41, 34, 38, 57], ⟨346, true, (77727/500000)⟩⟩, ⟨.polynomial 89, [95, 25, 30, 81, 31, 78, 68], ⟨578, true, (69897/500000)⟩⟩, ⟨.polynomial 90, [104, 25, 17, 90, 103, 4, 61], ⟨56, true, (10811/62500)⟩⟩, ⟨.polynomial 35, [105, 78, 37, 97, 24, 84, 70], ⟨257, true, (127457/1000000)⟩⟩]
def state39 : List Endpoint := [⟨257, true, (127457/1000000)⟩, ⟨56, true, (10811/62500)⟩, ⟨578, true, (69897/500000)⟩, ⟨346, true, (77727/500000)⟩, ⟨369, true, (34529/250000)⟩, ⟨467, true, (187853/1000000)⟩, ⟨456, true, (218391/1000000)⟩, ⟨126, true, (158487/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [103, 80, 89, 98, 37, 85, 72], ⟨357, true, (172093/1000000)⟩⟩, ⟨.polynomial 105, [20, 78, 83, 34, 98, 15, 72], ⟨178, true, (99411/500000)⟩⟩, ⟨.polynomial 91, [105, 80, 21, 51, 39, 83, 56], ⟨79, true, (30649/200000)⟩⟩, ⟨.polynomial 41, [92, 80, 26, 84, 91, 81, 61], ⟨379, true, (103891/1000000)⟩⟩, ⟨.polynomial 43, [14, 1, 85], ⟨49, true, (467317/1000000)⟩⟩, ⟨.polynomial 44, [103, 23, 85], ⟨15, true, (356473/1000000)⟩⟩, ⟨.polynomial 45, [104, 3, 85], ⟨59, true, (67849/200000)⟩⟩, ⟨.polynomial 93, [52, 99, 16], ⟨235, true, (97151/250000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (97151/250000)⟩, ⟨59, true, (67849/200000)⟩, ⟨15, true, (356473/1000000)⟩, ⟨49, true, (467317/1000000)⟩, ⟨379, true, (103891/1000000)⟩, ⟨79, true, (30649/200000)⟩, ⟨178, true, (99411/500000)⟩, ⟨357, true, (172093/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [53, 32, 12], ⟨239, true, (435089/1000000)⟩⟩, ⟨.polynomial 48, [102, 101, 15], ⟨245, true, (404391/1000000)⟩⟩, ⟨.polynomial 106, [103, 56, 15], ⟨247, true, (76861/200000)⟩⟩, ⟨.polynomial 49, [11, 28, 91], ⟨125, true, (460029/1000000)⟩⟩, ⟨.polynomial 51, [12, 23, 91], ⟨259, true, (46883/125000)⟩⟩, ⟨.polynomial 53, [104, 37, 60], ⟨289, true, (441393/1000000)⟩⟩, ⟨.polynomial 54, [66, 10, 95], ⟨349, true, (17247/40000)⟩⟩, ⟨.polynomial 94, [14, 30, 95], ⟨135, true, (268829/500000)⟩⟩]
def state41 : List Endpoint := [⟨135, true, (268829/500000)⟩, ⟨349, true, (17247/40000)⟩, ⟨289, true, (441393/1000000)⟩, ⟨259, true, (46883/125000)⟩, ⟨125, true, (460029/1000000)⟩, ⟨247, true, (76861/200000)⟩, ⟨245, true, (404391/1000000)⟩, ⟨239, true, (435089/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [30, 97, 93], ⟨489, true, (357493/1000000)⟩⟩, ⟨.polynomial 56, [97, 19, 15], ⟨158, true, (6744/15625)⟩⟩, ⟨.polynomial 96, [10, 82], ⟨234, true, (159807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [95, 22, 118, 120, 117, 18, 104], ⟨567, true, (101901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [95, 107, 64, 121, 53, 59, 18], ⟨678, true, (161841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [96, 108, 65, 122, 18, 17, 99], ⟨679, true, (104363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [97, 109, 66, 123, 54, 44, 34], ⟨689, true, (45887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [97, 27, 66, 124, 59, 111, 6], ⟨468, true, (5177/31250)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (5177/31250)⟩, ⟨689, true, (45887/250000)⟩, ⟨679, true, (104363/1000000)⟩, ⟨678, true, (161841/1000000)⟩, ⟨567, true, (101901/1000000)⟩, ⟨234, true, (159807/1000000)⟩, ⟨158, true, (6744/15625)⟩, ⟨489, true, (357493/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [94, 103, 21, 122, 128, 116, 48], ⟨267, true, (25891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [93, 2, 68, 121, 132, 120, 16], ⟨236, true, (129297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [92, 35, 118, 0, 67, 66, 124], ⟨67, true, (147709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [92, 114, 34, 1, 57, 48, 9], ⟨568, true, (200341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 34, 120, 121, 133, 47, 22], ⟨16, true, (87571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [93, 35, 121, 122, 54, 24, 22], ⟨69, true, (40727/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [94, 36, 122, 123, 68, 17], ⟨269, true, (168227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 47, 38, 124, 126, 119, 54], ⟨368, true, (19581/200000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (19581/200000)⟩, ⟨269, true, (168227/1000000)⟩, ⟨69, true, (40727/200000)⟩, ⟨16, true, (87571/500000)⟩, ⟨568, true, (200341/1000000)⟩, ⟨67, true, (147709/1000000)⟩, ⟨236, true, (129297/1000000)⟩, ⟨267, true, (25891/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨368, true, (19581/200000)⟩, ⟨269, true, (168227/1000000)⟩, ⟨69, true, (40727/200000)⟩, ⟨16, true, (87571/500000)⟩, ⟨568, true, (200341/1000000)⟩, ⟨67, true, (147709/1000000)⟩, ⟨236, true, (129297/1000000)⟩, ⟨267, true, (25891/250000)⟩, ⟨468, true, (5177/31250)⟩, ⟨689, true, (45887/250000)⟩, ⟨679, true, (104363/1000000)⟩, ⟨678, true, (161841/1000000)⟩, ⟨567, true, (101901/1000000)⟩, ⟨234, true, (159807/1000000)⟩, ⟨489, true, (357493/1000000)⟩, ⟨135, true, (268829/500000)⟩, ⟨349, true, (17247/40000)⟩, ⟨289, true, (441393/1000000)⟩, ⟨125, true, (460029/1000000)⟩, ⟨247, true, (76861/200000)⟩, ⟨245, true, (404391/1000000)⟩, ⟨15, true, (356473/1000000)⟩, ⟨379, true, (103891/1000000)⟩, ⟨357, true, (172093/1000000)⟩, ⟨257, true, (127457/1000000)⟩, ⟨56, true, (10811/62500)⟩, ⟨578, true, (69897/500000)⟩, ⟨346, true, (77727/500000)⟩, ⟨369, true, (34529/250000)⟩, ⟨467, true, (187853/1000000)⟩, ⟨126, true, (158487/1000000)⟩, ⟨168, true, (124289/1000000)⟩, ⟨279, true, (154607/1000000)⟩, ⟨129, true, (12169/100000)⟩, ⟨14, true, (361513/1000000)⟩, ⟨248, true, (74359/500000)⟩, ⟨389, true, (121913/1000000)⟩, ⟨138, true, (4351/31250)⟩, ⟨25, true, (2956/15625)⟩, ⟨156, true, (350113/1000000)⟩, ⟨13, true, (36021/100000)⟩, ⟨249, true, (44653/62500)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 26, 28, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 45, 51, 52, 54, 55, 58, 59, 69, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [42, 29, 7, 84, 33, 73, 69], ⟨169, true, (133893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [54, 73, 33, 20, 36, 15], ⟨478, true, (43131/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [46, 73, 76, 78, 99, 40, 98], ⟨27, true, (40027/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 74, 77, 79, 97, 96, 43], ⟨37, true, (208847/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [48, 75, 78, 80, 38, 25], ⟨17, true, (170749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [49, 76, 79, 81, 90, 23], ⟨127, true, (239637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [50, 77, 80, 82, 86, 21], ⟨137, true, (272681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [55, 76, 79, 81, 86, 44, 43], ⟨378, true, (3389/31250)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (3389/31250)⟩, ⟨137, true, (272681/1000000)⟩, ⟨127, true, (239637/1000000)⟩, ⟨17, true, (170749/1000000)⟩, ⟨37, true, (208847/500000)⟩, ⟨27, true, (40027/250000)⟩, ⟨478, true, (43131/250000)⟩, ⟨169, true, (133893/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [55, 76, 80, 6, 49, 25], ⟨279, true, (30927/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [55, 77, 79, 35, 48, 40, 8], ⟨167, true, (9801/62500)⟩⟩, ⟨.polynomial 62, [17, 20], ⟨249, true, (714777/1000000)⟩⟩, ⟨.polynomial 63, [103, 14, 89], ⟨13, true, (180571/500000)⟩⟩, ⟨.polynomial 64, [102, 99, 20], ⟨48, true, (21979/62500)⟩⟩, ⟨.polynomial 65, [102, 8, 84], ⟨15, true, (356749/1000000)⟩⟩, ⟨.polynomial 66, [39, 101, 18], ⟨58, true, (466317/1000000)⟩⟩, ⟨.polynomial 67, [20, 102, 26], ⟨78, true, (8051/20000)⟩⟩]
def state45 : List Endpoint := [⟨78, true, (8051/20000)⟩, ⟨58, true, (466317/1000000)⟩, ⟨15, true, (356749/1000000)⟩, ⟨48, true, (21979/62500)⟩, ⟨13, true, (180571/500000)⟩, ⟨249, true, (714777/1000000)⟩, ⟨167, true, (9801/62500)⟩, ⟨279, true, (30927/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 68, [103, 18, 25], ⟨89, true, (480183/1000000)⟩⟩, ⟨.polynomial 69, [23, 47, 95], ⟨123, true, (23799/62500)⟩⟩, ⟨.polynomial 70, [24, 19, 46], ⟨239, true, (10891/25000)⟩⟩, ⟨.polynomial 71, [103, 26, 48], ⟨247, true, (384417/1000000)⟩⟩, ⟨.polynomial 72, [44, 14, 91], ⟨125, true, (230047/500000)⟩⟩, ⟨.polynomial 73, [104, 103, 25], ⟨258, true, (386341/1000000)⟩⟩, ⟨.polynomial 74, [46, 13, 92], ⟨259, true, (93773/250000)⟩⟩, ⟨.polynomial 76, [105, 24, 32], ⟨289, true, (17791/40000)⟩⟩]
def state46 : List Endpoint := [⟨289, true, (17791/40000)⟩, ⟨259, true, (93773/250000)⟩, ⟨258, true, (386341/1000000)⟩, ⟨125, true, (230047/500000)⟩, ⟨247, true, (384417/1000000)⟩, ⟨239, true, (10891/25000)⟩, ⟨123, true, (23799/62500)⟩, ⟨89, true, (480183/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨289, true, (17791/40000)⟩, ⟨259, true, (93773/250000)⟩, ⟨258, true, (386341/1000000)⟩, ⟨125, true, (230047/500000)⟩, ⟨247, true, (384417/1000000)⟩, ⟨239, true, (10891/25000)⟩, ⟨123, true, (23799/62500)⟩, ⟨89, true, (480183/1000000)⟩, ⟨78, true, (8051/20000)⟩, ⟨58, true, (466317/1000000)⟩, ⟨15, true, (356749/1000000)⟩, ⟨48, true, (21979/62500)⟩, ⟨13, true, (180571/500000)⟩, ⟨249, true, (714777/1000000)⟩, ⟨167, true, (9801/62500)⟩, ⟨378, true, (3389/31250)⟩, ⟨137, true, (272681/1000000)⟩, ⟨37, true, (208847/500000)⟩, ⟨27, true, (40027/250000)⟩, ⟨478, true, (43131/250000)⟩, ⟨368, true, (19581/200000)⟩, ⟨69, true, (40727/200000)⟩, ⟨16, true, (87571/500000)⟩, ⟨236, true, (129297/1000000)⟩, ⟨267, true, (25891/250000)⟩, ⟨689, true, (45887/250000)⟩, ⟨567, true, (101901/1000000)⟩, ⟨234, true, (159807/1000000)⟩, ⟨349, true, (17247/40000)⟩, ⟨245, true, (404391/1000000)⟩, ⟨379, true, (103891/1000000)⟩, ⟨357, true, (172093/1000000)⟩, ⟨346, true, (77727/500000)⟩, ⟨129, true, (12169/100000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 24, 26, 27, 30, 31, 33, 36, 37, 40, 44, 46, 47, 51, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [31, 16, 63], ⟨135, true, (268887/500000)⟩⟩, ⟨.polynomial 78, [20, 65, 61], ⟨489, true, (89631/250000)⟩⟩, ⟨.polynomial 79, [65, 28, 16], ⟨156, true, (351717/1000000)⟩⟩, ⟨.polynomial 100, [92, 6, 91, 32, 49], ⟨25, true, (189361/1000000)⟩⟩, ⟨.polynomial 1, [93, 37, 92, 17, 50], ⟨29, true, (7161/62500)⟩⟩, ⟨.polynomial 3, [81, 6, 18, 80, 52], ⟨269, true, (84141/500000)⟩⟩, ⟨.polynomial 6, [12, 77, 84, 78, 56], ⟨138, true, (139463/1000000)⟩⟩, ⟨.polynomial 80, [85, 35, 12, 78, 57], ⟨389, true, (3817/31250)⟩⟩]
def state47 : List Endpoint := [⟨389, true, (3817/31250)⟩, ⟨138, true, (139463/1000000)⟩, ⟨269, true, (84141/500000)⟩, ⟨29, true, (7161/62500)⟩, ⟨25, true, (189361/1000000)⟩, ⟨156, true, (351717/1000000)⟩, ⟨489, true, (89631/250000)⟩, ⟨135, true, (268887/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 107, [81, 1, 79, 7, 45], ⟨358, true, (18651/200000)⟩⟩, ⟨.polynomial 101, [36, 7, 22, 80, 52], ⟨248, true, (15013/100000)⟩⟩, ⟨.polynomial 108, [14, 8, 0, 74, 55], ⟨478, true, (43293/250000)⟩⟩, ⟨.polynomial 10, [23, 80, 21, 83, 53], ⟨14, true, (362807/1000000)⟩⟩, ⟨.polynomial 11, [0, 75, 22, 78, 48], ⟨17, true, (85561/500000)⟩⟩, ⟨.polynomial 13, [90, 76, 16, 79, 49], ⟨127, true, (239653/1000000)⟩⟩, ⟨.polynomial 82, [86, 11, 84, 83, 56], ⟨146, true, (136979/500000)⟩⟩, ⟨.polynomial 14, [87, 78, 14, 81, 51], ⟨137, true, (68177/250000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (68177/250000)⟩, ⟨146, true, (136979/500000)⟩, ⟨127, true, (239653/1000000)⟩, ⟨17, true, (85561/500000)⟩, ⟨14, true, (362807/1000000)⟩, ⟨478, true, (43293/250000)⟩, ⟨248, true, (15013/100000)⟩, ⟨358, true, (18651/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [11, 81, 96, 29, 70], ⟨129, true, (7611/62500)⟩⟩, ⟨.polynomial 84, [97, 15, 24, 82, 71], ⟨189, true, (8279/40000)⟩⟩, ⟨.polynomial 17, [31, 78, 18, 82, 57], ⟨279, true, (38783/250000)⟩⟩, ⟨.polynomial 23, [92, 6, 88, 36, 91, 100, 61], ⟨47, true, (110841/500000)⟩⟩, ⟨.polynomial 86, [19, 99, 17, 103, 90, 29, 72], ⟨356, true, (167453/1000000)⟩⟩, ⟨.polynomial 87, [91, 23, 41, 24, 14, 96, 70], ⟨168, true, (124763/1000000)⟩⟩, ⟨.polynomial 103, [91, 109, 32, 98, 10, 97, 78], ⟨126, true, (158921/1000000)⟩⟩, ⟨.polynomial 30, [52, 93, 98, 95, 99, 22, 71], ⟨456, true, (27321/125000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (27321/125000)⟩, ⟨126, true, (158921/1000000)⟩, ⟨168, true, (124763/1000000)⟩, ⟨356, true, (167453/1000000)⟩, ⟨47, true, (110841/500000)⟩, ⟨279, true, (38783/250000)⟩, ⟨189, true, (8279/40000)⟩, ⟨129, true, (7611/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [100, 8, 48, 96, 28, 94, 72], ⟨467, true, (3763/20000)⟩⟩, ⟨.polynomial 32, [90, 48, 8, 57, 38, 95, 71], ⟨369, true, (34649/250000)⟩⟩, ⟨.polynomial 104, [16, 0, 24, 49, 39, 46, 70], ⟨346, true, (39117/250000)⟩⟩, ⟨.polynomial 89, [108, 25, 35, 94, 36, 91, 81], ⟨578, true, (70603/500000)⟩⟩, ⟨.polynomial 90, [117, 25, 16, 103, 116, 4, 74], ⟨56, true, (86821/500000)⟩⟩, ⟨.polynomial 35, [118, 91, 42, 110, 24, 97, 83], ⟨257, true, (127511/1000000)⟩⟩, ⟨.polynomial 36, [116, 93, 102, 111, 42, 98, 85], ⟨357, true, (10763/62500)⟩⟩, ⟨.polynomial 105, [19, 91, 96, 39, 111, 20, 85], ⟨178, true, (200597/1000000)⟩⟩]
def state50 : List Endpoint := [⟨178, true, (200597/1000000)⟩, ⟨357, true, (10763/62500)⟩, ⟨257, true, (127511/1000000)⟩, ⟨56, true, (86821/500000)⟩, ⟨578, true, (70603/500000)⟩, ⟨346, true, (39117/250000)⟩, ⟨369, true, (34649/250000)⟩, ⟨467, true, (3763/20000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 91, [118, 93, 20, 62, 44, 96, 69], ⟨79, true, (7679/50000)⟩⟩, ⟨.polynomial 41, [105, 93, 26, 97, 104, 94, 74], ⟨379, true, (1299/12500)⟩⟩, ⟨.polynomial 43, [14, 1, 98], ⟨49, true, (234131/500000)⟩⟩, ⟨.polynomial 44, [116, 22, 98], ⟨15, true, (178561/500000)⟩⟩, ⟨.polynomial 45, [117, 3, 98], ⟨59, true, (16979/50000)⟩⟩, ⟨.polynomial 93, [60, 112, 16], ⟨235, true, (1559/4000)⟩⟩, ⟨.polynomial 47, [61, 32, 12], ⟨239, true, (17447/40000)⟩⟩, ⟨.polynomial 48, [115, 114, 15], ⟨245, true, (50571/125000)⟩⟩]
def state51 : List Endpoint := [⟨245, true, (50571/125000)⟩, ⟨239, true, (17447/40000)⟩, ⟨235, true, (1559/4000)⟩, ⟨59, true, (16979/50000)⟩, ⟨15, true, (178561/500000)⟩, ⟨49, true, (234131/500000)⟩, ⟨379, true, (1299/12500)⟩, ⟨79, true, (7679/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 106, [116, 64, 15], ⟨247, true, (192357/500000)⟩⟩, ⟨.polynomial 49, [11, 27, 104], ⟨125, true, (115041/250000)⟩⟩, ⟨.polynomial 51, [12, 23, 104], ⟨259, true, (375643/1000000)⟩⟩, ⟨.polynomial 53, [117, 37, 68], ⟨289, true, (44483/100000)⟩⟩, ⟨.polynomial 54, [79, 10, 108], ⟨349, true, (107801/250000)⟩⟩, ⟨.polynomial 94, [14, 29, 108], ⟨135, true, (134479/250000)⟩⟩, ⟨.polynomial 55, [35, 110, 106], ⟨489, true, (89793/250000)⟩⟩, ⟨.polynomial 56, [110, 19, 15], ⟨158, true, (434803/1000000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (434803/1000000)⟩, ⟨489, true, (89793/250000)⟩, ⟨135, true, (134479/250000)⟩, ⟨349, true, (107801/250000)⟩, ⟨289, true, (44483/100000)⟩, ⟨259, true, (375643/1000000)⟩, ⟨125, true, (115041/250000)⟩, ⟨247, true, (192357/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 96, [10, 95], ⟨234, true, (160279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [108, 22, 131, 133, 130, 18, 117], ⟨567, true, (50957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [108, 120, 72, 134, 58, 65, 18], ⟨678, true, (1303/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [109, 121, 73, 135, 18, 17, 112], ⟨679, true, (52217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [110, 122, 74, 136, 59, 44, 34], ⟨689, true, (184549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [110, 27, 74, 137, 64, 124, 6], ⟨468, true, (166249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [107, 116, 21, 135, 141, 129, 48], ⟨267, true, (12951/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [106, 2, 76, 134, 145, 133, 16], ⟨236, true, (32353/250000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (32353/250000)⟩, ⟨267, true, (12951/125000)⟩, ⟨468, true, (166249/1000000)⟩, ⟨689, true, (184549/1000000)⟩, ⟨679, true, (52217/500000)⟩, ⟨678, true, (1303/8000)⟩, ⟨567, true, (50957/500000)⟩, ⟨234, true, (160279/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨236, true, (32353/250000)⟩, ⟨267, true, (12951/125000)⟩, ⟨468, true, (166249/1000000)⟩, ⟨689, true, (184549/1000000)⟩, ⟨679, true, (52217/500000)⟩, ⟨678, true, (1303/8000)⟩, ⟨567, true, (50957/500000)⟩, ⟨234, true, (160279/1000000)⟩, ⟨158, true, (434803/1000000)⟩, ⟨489, true, (89793/250000)⟩, ⟨135, true, (134479/250000)⟩, ⟨349, true, (107801/250000)⟩, ⟨289, true, (44483/100000)⟩, ⟨259, true, (375643/1000000)⟩, ⟨125, true, (115041/250000)⟩, ⟨247, true, (192357/500000)⟩, ⟨245, true, (50571/125000)⟩, ⟨59, true, (16979/50000)⟩, ⟨15, true, (178561/500000)⟩, ⟨49, true, (234131/500000)⟩, ⟨379, true, (1299/12500)⟩, ⟨357, true, (10763/62500)⟩, ⟨257, true, (127511/1000000)⟩, ⟨56, true, (86821/500000)⟩, ⟨578, true, (70603/500000)⟩, ⟨346, true, (39117/250000)⟩, ⟨369, true, (34649/250000)⟩, ⟨467, true, (3763/20000)⟩, ⟨456, true, (27321/125000)⟩, ⟨126, true, (158921/1000000)⟩, ⟨168, true, (124763/1000000)⟩, ⟨356, true, (167453/1000000)⟩, ⟨279, true, (38783/250000)⟩, ⟨129, true, (7611/62500)⟩, ⟨146, true, (136979/500000)⟩, ⟨14, true, (362807/1000000)⟩, ⟨248, true, (15013/100000)⟩, ⟨358, true, (18651/200000)⟩, ⟨389, true, (3817/31250)⟩, ⟨138, true, (139463/1000000)⟩, ⟨29, true, (7161/62500)⟩, ⟨25, true, (189361/1000000)⟩, ⟨156, true, (351717/1000000)⟩, ⟨258, true, (386341/1000000)⟩, ⟨13, true, (180571/500000)⟩, ⟨249, true, (714777/1000000)⟩, ⟨37, true, (208847/500000)⟩, ⟨27, true, (40027/250000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 44, 46, 47, 48, 49, 51, 52, 53, 58, 68, 69, 73, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [63, 31, 89, 0, 47, 46, 95], ⟨67, true, (74013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [63, 85, 30, 1, 44, 38, 9], ⟨568, true, (8061/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 30, 91, 92, 104, 37, 20], ⟨16, true, (87721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [64, 31, 92, 93, 43, 22, 20], ⟨69, true, (203929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 32, 93, 94, 49, 17], ⟨269, true, (168367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 39, 34, 95, 97, 90, 44], ⟨368, true, (97929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [54, 33, 7, 96, 39, 85, 81], ⟨169, true, (33487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [66, 85, 39, 22, 43, 16], ⟨478, true, (86789/500000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (86789/500000)⟩, ⟨169, true, (33487/250000)⟩, ⟨368, true, (97929/1000000)⟩, ⟨269, true, (168367/1000000)⟩, ⟨69, true, (203929/1000000)⟩, ⟨16, true, (87721/500000)⟩, ⟨568, true, (8061/40000)⟩, ⟨67, true, (74013/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 85, 88, 90, 111, 49, 110], ⟨27, true, (3203/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 86, 89, 91, 109, 108, 53], ⟨37, true, (418183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [60, 87, 90, 92, 45, 28], ⟨17, true, (171211/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [61, 88, 91, 93, 102, 25], ⟨127, true, (23967/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [62, 89, 92, 94, 98, 22], ⟨137, true, (136371/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [67, 88, 91, 93, 98, 52, 51], ⟨378, true, (108543/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [67, 88, 92, 6, 59, 26], ⟨279, true, (155139/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [67, 89, 91, 39, 57, 45, 8], ⟨167, true, (157377/1000000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (157377/1000000)⟩, ⟨279, true, (155139/1000000)⟩, ⟨378, true, (108543/1000000)⟩, ⟨137, true, (136371/500000)⟩, ⟨127, true, (23967/100000)⟩, ⟨17, true, (171211/1000000)⟩, ⟨37, true, (418183/1000000)⟩, ⟨27, true, (3203/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [17, 20], ⟨249, true, (178723/250000)⟩⟩, ⟨.polynomial 63, [115, 14, 101], ⟨13, true, (180721/500000)⟩⟩, ⟨.polynomial 64, [114, 111, 20], ⟨48, true, (352249/1000000)⟩⟩, ⟨.polynomial 65, [114, 8, 96], ⟨15, true, (357211/1000000)⟩⟩, ⟨.polynomial 66, [43, 113, 18], ⟨58, true, (468167/1000000)⟩⟩, ⟨.polynomial 67, [20, 114, 26], ⟨78, true, (403901/1000000)⟩⟩, ⟨.polynomial 68, [115, 18, 25], ⟨89, true, (240739/500000)⟩⟩, ⟨.polynomial 69, [23, 52, 107], ⟨123, true, (381333/1000000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (381333/1000000)⟩, ⟨89, true, (240739/500000)⟩, ⟨78, true, (403901/1000000)⟩, ⟨58, true, (468167/1000000)⟩, ⟨15, true, (357211/1000000)⟩, ⟨48, true, (352249/1000000)⟩, ⟨13, true, (180721/500000)⟩, ⟨249, true, (178723/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨123, true, (381333/1000000)⟩, ⟨89, true, (240739/500000)⟩, ⟨78, true, (403901/1000000)⟩, ⟨58, true, (468167/1000000)⟩, ⟨15, true, (357211/1000000)⟩, ⟨48, true, (352249/1000000)⟩, ⟨13, true, (180721/500000)⟩, ⟨249, true, (178723/250000)⟩, ⟨167, true, (157377/1000000)⟩, ⟨279, true, (155139/1000000)⟩, ⟨378, true, (108543/1000000)⟩, ⟨137, true, (136371/500000)⟩, ⟨127, true, (23967/100000)⟩, ⟨37, true, (418183/1000000)⟩, ⟨27, true, (3203/20000)⟩, ⟨478, true, (86789/500000)⟩, ⟨368, true, (97929/1000000)⟩, ⟨269, true, (168367/1000000)⟩, ⟨69, true, (203929/1000000)⟩, ⟨16, true, (87721/500000)⟩, ⟨568, true, (8061/40000)⟩, ⟨236, true, (32353/250000)⟩, ⟨267, true, (12951/125000)⟩, ⟨689, true, (184549/1000000)⟩, ⟨567, true, (50957/500000)⟩, ⟨234, true, (160279/1000000)⟩, ⟨349, true, (107801/250000)⟩, ⟨245, true, (50571/125000)⟩, ⟨379, true, (1299/12500)⟩, ⟨357, true, (10763/62500)⟩, ⟨257, true, (127511/1000000)⟩, ⟨346, true, (39117/250000)⟩, ⟨369, true, (34649/250000)⟩, ⟨467, true, (3763/20000)⟩, ⟨129, true, (7611/62500)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 30, 31, 35, 40, 44, 45, 46, 49, 50, 51, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 70, [21, 17, 32], ⟨239, true, (3491/8000)⟩⟩, ⟨.polynomial 71, [78, 23, 34], ⟨247, true, (192379/500000)⟩⟩, ⟨.polynomial 72, [32, 14, 66], ⟨125, true, (460181/1000000)⟩⟩, ⟨.polynomial 73, [79, 78, 23], ⟨258, true, (15501/40000)⟩⟩, ⟨.polynomial 74, [34, 13, 67], ⟨259, true, (7513/20000)⟩⟩, ⟨.polynomial 76, [80, 22, 28], ⟨289, true, (111479/250000)⟩⟩, ⟨.polynomial 98, [35, 17, 70], ⟨135, true, (10759/20000)⟩⟩, ⟨.polynomial 78, [22, 72, 68], ⟨489, true, (179789/500000)⟩⟩]
def state57 : List Endpoint := [⟨489, true, (179789/500000)⟩, ⟨135, true, (10759/20000)⟩, ⟨289, true, (111479/250000)⟩, ⟨259, true, (7513/20000)⟩, ⟨258, true, (15501/40000)⟩, ⟨125, true, (460181/1000000)⟩, ⟨247, true, (192379/500000)⟩, ⟨239, true, (3491/8000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [72, 32, 16], ⟨156, true, (352291/1000000)⟩⟩, ⟨.polynomial 100, [99, 6, 98, 36, 56], ⟨25, true, (5919/31250)⟩⟩, ⟨.polynomial 1, [100, 44, 99, 17, 57], ⟨29, true, (14327/125000)⟩⟩, ⟨.polynomial 3, [88, 6, 18, 87, 59], ⟨269, true, (84193/500000)⟩⟩, ⟨.polynomial 6, [12, 84, 91, 85, 63], ⟨138, true, (139541/1000000)⟩⟩, ⟨.polynomial 80, [92, 39, 12, 85, 64], ⟨389, true, (122251/1000000)⟩⟩, ⟨.polynomial 107, [88, 1, 86, 7, 52], ⟨358, true, (93291/1000000)⟩⟩, ⟨.polynomial 101, [40, 7, 22, 87, 59], ⟨248, true, (150553/1000000)⟩⟩]
def state58 : List Endpoint := [⟨248, true, (150553/1000000)⟩, ⟨358, true, (93291/1000000)⟩, ⟨389, true, (122251/1000000)⟩, ⟨138, true, (139541/1000000)⟩, ⟨269, true, (84193/500000)⟩, ⟨29, true, (14327/125000)⟩, ⟨25, true, (5919/31250)⟩, ⟨156, true, (352291/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 108, [14, 8, 0, 81, 62], ⟨478, true, (173819/1000000)⟩⟩, ⟨.polynomial 10, [23, 87, 21, 90, 60], ⟨14, true, (363223/1000000)⟩⟩, ⟨.polynomial 11, [0, 82, 22, 85, 55], ⟨17, true, (171331/1000000)⟩⟩, ⟨.polynomial 13, [97, 83, 16, 86, 56], ⟨127, true, (119837/500000)⟩⟩, ⟨.polynomial 82, [93, 11, 91, 90, 63], ⟨146, true, (274357/1000000)⟩⟩, ⟨.polynomial 14, [94, 85, 14, 88, 58], ⟨137, true, (1091/4000)⟩⟩, ⟨.polynomial 16, [11, 88, 103, 29, 77], ⟨129, true, (121803/1000000)⟩⟩, ⟨.polynomial 84, [104, 15, 24, 89, 78], ⟨189, true, (25943/125000)⟩⟩]
def state59 : List Endpoint := [⟨189, true, (25943/125000)⟩, ⟨129, true, (121803/1000000)⟩, ⟨137, true, (1091/4000)⟩, ⟨146, true, (274357/1000000)⟩, ⟨127, true, (119837/500000)⟩, ⟨17, true, (171331/1000000)⟩, ⟨14, true, (363223/1000000)⟩, ⟨478, true, (173819/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 17, [31, 85, 18, 89, 64], ⟨279, true, (1553/10000)⟩⟩, ⟨.polynomial 23, [99, 6, 95, 38, 98, 107, 68], ⟨47, true, (221867/1000000)⟩⟩, ⟨.polynomial 86, [19, 106, 17, 110, 97, 29, 79], ⟨356, true, (83887/500000)⟩⟩, ⟨.polynomial 87, [98, 23, 43, 24, 14, 103, 77], ⟨168, true, (24989/200000)⟩⟩, ⟨.polynomial 103, [98, 116, 32, 105, 10, 104, 85], ⟨126, true, (159061/1000000)⟩⟩, ⟨.polynomial 30, [56, 100, 105, 102, 106, 22, 78], ⟨456, true, (109309/500000)⟩⟩, ⟨.polynomial 31, [107, 8, 52, 103, 28, 101, 79], ⟨467, true, (47061/250000)⟩⟩, ⟨.polynomial 32, [97, 52, 8, 62, 38, 102, 78], ⟨369, true, (13879/100000)⟩⟩]
def state60 : List Endpoint := [⟨369, true, (13879/100000)⟩, ⟨467, true, (47061/250000)⟩, ⟨456, true, (109309/500000)⟩, ⟨126, true, (159061/1000000)⟩, ⟨168, true, (24989/200000)⟩, ⟨356, true, (83887/500000)⟩, ⟨47, true, (221867/1000000)⟩, ⟨279, true, (1553/10000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 104, [16, 0, 24, 53, 39, 48, 77], ⟨346, true, (156803/1000000)⟩⟩, ⟨.polynomial 89, [115, 25, 35, 101, 36, 98, 88], ⟨578, true, (28339/200000)⟩⟩, ⟨.polynomial 90, [124, 25, 16, 110, 123, 4, 81], ⟨56, true, (1391/8000)⟩⟩, ⟨.polynomial 35, [125, 98, 42, 117, 24, 104, 90], ⟨257, true, (127529/1000000)⟩⟩, ⟨.polynomial 36, [123, 100, 109, 118, 42, 105, 92], ⟨357, true, (34449/200000)⟩⟩, ⟨.polynomial 105, [19, 98, 103, 39, 118, 20, 92], ⟨178, true, (40237/200000)⟩⟩, ⟨.polynomial 91, [125, 100, 20, 66, 44, 103, 76], ⟨79, true, (76847/500000)⟩⟩, ⟨.polynomial 41, [112, 100, 26, 104, 111, 101, 81], ⟨379, true, (10393/100000)⟩⟩]
def state61 : List Endpoint := [⟨379, true, (10393/100000)⟩, ⟨79, true, (76847/500000)⟩, ⟨178, true, (40237/200000)⟩, ⟨357, true, (34449/200000)⟩, ⟨257, true, (127529/1000000)⟩, ⟨56, true, (1391/8000)⟩, ⟨578, true, (28339/200000)⟩, ⟨346, true, (156803/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [14, 1, 105], ⟨49, true, (468561/1000000)⟩⟩, ⟨.polynomial 44, [123, 22, 105], ⟨15, true, (357331/1000000)⟩⟩, ⟨.polynomial 45, [124, 3, 105], ⟨59, true, (169847/500000)⟩⟩, ⟨.polynomial 93, [64, 119, 16], ⟨235, true, (195093/500000)⟩⟩, ⟨.polynomial 47, [65, 32, 12], ⟨239, true, (109147/250000)⟩⟩, ⟨.polynomial 48, [122, 121, 15], ⟨245, true, (202309/500000)⟩⟩, ⟨.polynomial 106, [123, 68, 15], ⟨247, true, (96213/250000)⟩⟩, ⟨.polynomial 49, [11, 27, 111], ⟨125, true, (460203/1000000)⟩⟩]
def state62 : List Endpoint := [⟨125, true, (460203/1000000)⟩, ⟨247, true, (96213/250000)⟩, ⟨245, true, (202309/500000)⟩, ⟨239, true, (109147/250000)⟩, ⟨235, true, (195093/500000)⟩, ⟨59, true, (169847/500000)⟩, ⟨15, true, (357331/1000000)⟩, ⟨49, true, (468561/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨125, true, (460203/1000000)⟩, ⟨247, true, (96213/250000)⟩, ⟨245, true, (202309/500000)⟩, ⟨239, true, (109147/250000)⟩, ⟨235, true, (195093/500000)⟩, ⟨59, true, (169847/500000)⟩, ⟨15, true, (357331/1000000)⟩, ⟨49, true, (468561/1000000)⟩, ⟨379, true, (10393/100000)⟩, ⟨79, true, (76847/500000)⟩, ⟨178, true, (40237/200000)⟩, ⟨357, true, (34449/200000)⟩, ⟨257, true, (127529/1000000)⟩, ⟨56, true, (1391/8000)⟩, ⟨578, true, (28339/200000)⟩, ⟨346, true, (156803/1000000)⟩, ⟨369, true, (13879/100000)⟩, ⟨467, true, (47061/250000)⟩, ⟨456, true, (109309/500000)⟩, ⟨126, true, (159061/1000000)⟩, ⟨168, true, (24989/200000)⟩, ⟨356, true, (83887/500000)⟩, ⟨279, true, (1553/10000)⟩, ⟨189, true, (25943/125000)⟩, ⟨129, true, (121803/1000000)⟩, ⟨137, true, (1091/4000)⟩, ⟨146, true, (274357/1000000)⟩, ⟨14, true, (363223/1000000)⟩, ⟨478, true, (173819/1000000)⟩, ⟨248, true, (150553/1000000)⟩, ⟨358, true, (93291/1000000)⟩, ⟨389, true, (122251/1000000)⟩, ⟨138, true, (139541/1000000)⟩, ⟨269, true, (84193/500000)⟩, ⟨29, true, (14327/125000)⟩, ⟨25, true, (5919/31250)⟩, ⟨156, true, (352291/1000000)⟩, ⟨258, true, (15501/40000)⟩, ⟨89, true, (240739/500000)⟩, ⟨78, true, (403901/1000000)⟩, ⟨48, true, (352249/1000000)⟩, ⟨13, true, (180721/500000)⟩, ⟨249, true, (178723/250000)⟩, ⟨378, true, (108543/1000000)⟩, ⟨37, true, (418183/1000000)⟩, ⟨27, true, (3203/20000)⟩, ⟨69, true, (203929/1000000)⟩, ⟨16, true, (87721/500000)⟩, ⟨689, true, (184549/1000000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 49, 50, 53, 54, 55, 58, 61, 62, 66, 67, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [12, 22, 77], ⟨259, true, (375829/1000000)⟩⟩, ⟨.polynomial 53, [90, 34, 49], ⟨289, true, (89187/200000)⟩⟩, ⟨.polynomial 54, [52, 10, 81], ⟨349, true, (215607/500000)⟩⟩, ⟨.polynomial 94, [14, 28, 81], ⟨135, true, (107599/200000)⟩⟩, ⟨.polynomial 55, [32, 83, 79], ⟨489, true, (359819/1000000)⟩⟩, ⟨.polynomial 56, [83, 19, 15], ⟨158, true, (10897/25000)⟩⟩, ⟨.polynomial 96, [10, 68], ⟨234, true, (80229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 22, 104, 106, 103, 18, 90], ⟨567, true, (50959/500000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (50959/500000)⟩, ⟨234, true, (80229/500000)⟩, ⟨158, true, (10897/25000)⟩, ⟨489, true, (359819/1000000)⟩, ⟨135, true, (107599/200000)⟩, ⟨349, true, (215607/500000)⟩, ⟨289, true, (89187/200000)⟩, ⟨259, true, (375829/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 93, 55, 107, 47, 51, 18], ⟨678, true, (10201/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 94, 56, 108, 18, 17, 85], ⟨679, true, (104457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 95, 57, 109, 48, 41, 33], ⟨689, true, (23111/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 27, 57, 110, 51, 97, 6], ⟨468, true, (2081/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 89, 21, 108, 114, 102, 45], ⟨267, true, (51811/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 2, 59, 107, 118, 106, 16], ⟨236, true, (8091/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [78, 35, 104, 0, 59, 58, 110], ⟨67, true, (37031/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [78, 100, 34, 1, 52, 45, 9], ⟨568, true, (4039/20000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (4039/20000)⟩, ⟨67, true, (37031/250000)⟩, ⟨236, true, (8091/62500)⟩, ⟨267, true, (51811/500000)⟩, ⟨468, true, (2081/12500)⟩, ⟨689, true, (23111/125000)⟩, ⟨679, true, (104457/1000000)⟩, ⟨678, true, (10201/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [78, 34, 106, 107, 119, 43, 22], ⟨16, true, (87769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [79, 35, 107, 108, 51, 24, 22], ⟨69, true, (10201/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [80, 36, 108, 109, 60, 17], ⟨269, true, (84207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [80, 45, 38, 110, 112, 105, 51], ⟨368, true, (48969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [69, 37, 7, 111, 44, 100, 96], ⟨169, true, (26793/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [81, 100, 43, 22, 50, 16], ⟨478, true, (43491/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [73, 100, 103, 105, 126, 57, 125], ⟨27, true, (160161/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [74, 101, 104, 106, 124, 123, 64], ⟨37, true, (20917/50000)⟩⟩]
def state65 : List Endpoint := [⟨37, true, (20917/50000)⟩, ⟨27, true, (160161/1000000)⟩, ⟨478, true, (43491/250000)⟩, ⟨169, true, (26793/200000)⟩, ⟨368, true, (48969/500000)⟩, ⟨269, true, (84207/500000)⟩, ⟨69, true, (10201/50000)⟩, ⟨16, true, (87769/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨37, true, (20917/50000)⟩, ⟨27, true, (160161/1000000)⟩, ⟨478, true, (43491/250000)⟩, ⟨169, true, (26793/200000)⟩, ⟨368, true, (48969/500000)⟩, ⟨269, true, (84207/500000)⟩, ⟨69, true, (10201/50000)⟩, ⟨16, true, (87769/500000)⟩, ⟨568, true, (4039/20000)⟩, ⟨67, true, (37031/250000)⟩, ⟨236, true, (8091/62500)⟩, ⟨267, true, (51811/500000)⟩, ⟨468, true, (2081/12500)⟩, ⟨689, true, (23111/125000)⟩, ⟨679, true, (104457/1000000)⟩, ⟨678, true, (10201/62500)⟩, ⟨567, true, (50959/500000)⟩, ⟨234, true, (80229/500000)⟩, ⟨135, true, (107599/200000)⟩, ⟨349, true, (215607/500000)⟩, ⟨289, true, (89187/200000)⟩, ⟨125, true, (460203/1000000)⟩, ⟨245, true, (202309/500000)⟩, ⟨15, true, (357331/1000000)⟩, ⟨379, true, (10393/100000)⟩, ⟨357, true, (34449/200000)⟩, ⟨257, true, (127529/1000000)⟩, ⟨56, true, (1391/8000)⟩, ⟨578, true, (28339/200000)⟩, ⟨346, true, (156803/1000000)⟩, ⟨369, true, (13879/100000)⟩, ⟨467, true, (47061/250000)⟩, ⟨126, true, (159061/1000000)⟩, ⟨168, true, (24989/200000)⟩, ⟨129, true, (121803/1000000)⟩, ⟨14, true, (363223/1000000)⟩, ⟨389, true, (122251/1000000)⟩, ⟨138, true, (139541/1000000)⟩, ⟨156, true, (352291/1000000)⟩, ⟨249, true, (178723/250000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨149, false, (56999765263/126002000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 30, 32, 35, 36, 37, 38, 39, 40, 41, 43, 44, 48, 51, 55, 56, 60, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 69, 72, 74, 35, 23], ⟨17, true, (171359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 70, 73, 75, 84, 22], ⟨127, true, (239679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [44, 71, 74, 76, 80, 20], ⟨137, true, (272761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [49, 70, 73, 75, 80, 40, 39], ⟨378, true, (108581/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 70, 74, 6, 43, 24], ⟨279, true, (77651/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 71, 73, 33, 43, 38, 8], ⟨167, true, (9849/62500)⟩⟩, ⟨.polynomial 62, [17, 20], ⟨249, true, (714929/1000000)⟩⟩, ⟨.polynomial 63, [97, 14, 83], ⟨13, true, (180769/500000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (180769/500000)⟩, ⟨249, true, (714929/1000000)⟩, ⟨167, true, (9849/62500)⟩, ⟨279, true, (77651/500000)⟩, ⟨378, true, (108581/1000000)⟩, ⟨137, true, (272761/1000000)⟩, ⟨127, true, (239679/1000000)⟩, ⟨17, true, (171359/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [96, 93, 20], ⟨48, true, (2203/6250)⟩⟩, ⟨.polynomial 65, [96, 8, 78], ⟨15, true, (357359/1000000)⟩⟩, ⟨.polynomial 66, [37, 95, 18], ⟨58, true, (18753/40000)⟩⟩, ⟨.polynomial 67, [20, 96, 26], ⟨78, true, (20217/50000)⟩⟩, ⟨.polynomial 68, [97, 18, 25], ⟨89, true, (120477/250000)⟩⟩, ⟨.polynomial 69, [23, 45, 89], ⟨123, true, (381517/1000000)⟩⟩, ⟨.polynomial 70, [24, 19, 44], ⟨239, true, (21833/50000)⟩⟩, ⟨.polynomial 71, [97, 26, 46], ⟨247, true, (192433/500000)⟩⟩]
def state67 : List Endpoint := [⟨247, true, (192433/500000)⟩, ⟨239, true, (21833/50000)⟩, ⟨123, true, (381517/1000000)⟩, ⟨89, true, (120477/250000)⟩, ⟨78, true, (20217/50000)⟩, ⟨58, true, (18753/40000)⟩, ⟨15, true, (357359/1000000)⟩, ⟨48, true, (2203/6250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [42, 14, 85], ⟨125, true, (28763/62500)⟩⟩, ⟨.polynomial 73, [98, 97, 25], ⟨258, true, (7759/20000)⟩⟩, ⟨.polynomial 74, [44, 13, 86], ⟨259, true, (375831/1000000)⟩⟩, ⟨.polynomial 76, [99, 24, 32], ⟨289, true, (223151/500000)⟩⟩, ⟨.polynomial 98, [45, 17, 89], ⟨135, true, (269003/500000)⟩⟩, ⟨.polynomial 78, [23, 91, 87], ⟨489, true, (89991/250000)⟩⟩, ⟨.polynomial 79, [91, 38, 16], ⟨156, true, (176251/500000)⟩⟩, ⟨.polynomial 1, [118, 57, 117, 16, 75], ⟨29, true, (28657/250000)⟩⟩]
def state68 : List Endpoint := [⟨29, true, (28657/250000)⟩, ⟨156, true, (176251/500000)⟩, ⟨489, true, (89991/250000)⟩, ⟨135, true, (269003/500000)⟩, ⟨289, true, (223151/500000)⟩, ⟨259, true, (375831/1000000)⟩, ⟨258, true, (7759/20000)⟩, ⟨125, true, (28763/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨29, true, (28657/250000)⟩, ⟨156, true, (176251/500000)⟩, ⟨489, true, (89991/250000)⟩, ⟨135, true, (269003/500000)⟩, ⟨289, true, (223151/500000)⟩, ⟨259, true, (375831/1000000)⟩, ⟨258, true, (7759/20000)⟩, ⟨125, true, (28763/62500)⟩, ⟨247, true, (192433/500000)⟩, ⟨239, true, (21833/50000)⟩, ⟨123, true, (381517/1000000)⟩, ⟨89, true, (120477/250000)⟩, ⟨78, true, (20217/50000)⟩, ⟨58, true, (18753/40000)⟩, ⟨15, true, (357359/1000000)⟩, ⟨48, true, (2203/6250)⟩, ⟨13, true, (180769/500000)⟩, ⟨249, true, (714929/1000000)⟩, ⟨378, true, (108581/1000000)⟩, ⟨37, true, (20917/50000)⟩, ⟨27, true, (160161/1000000)⟩, ⟨368, true, (48969/500000)⟩, ⟨69, true, (10201/50000)⟩, ⟨16, true, (87769/500000)⟩, ⟨236, true, (8091/62500)⟩, ⟨267, true, (51811/500000)⟩, ⟨689, true, (23111/125000)⟩, ⟨234, true, (80229/500000)⟩, ⟨349, true, (215607/500000)⟩, ⟨245, true, (202309/500000)⟩, ⟨379, true, (10393/100000)⟩, ⟨346, true, (156803/1000000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 25, 28, 30, 31, 34, 35, 37, 41, 43, 46, 48, 53, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 3, [73, 5, 17, 72, 44], ⟨269, true, (8421/50000)⟩⟩, ⟨.polynomial 6, [11, 69, 76, 70, 48], ⟨138, true, (139567/1000000)⟩⟩, ⟨.polynomial 80, [77, 30, 11, 70, 49], ⟨389, true, (122293/1000000)⟩⟩, ⟨.polynomial 107, [73, 1, 71, 6, 38], ⟨358, true, (93303/1000000)⟩⟩, ⟨.polynomial 101, [31, 6, 21, 72, 44], ⟨248, true, (15071/100000)⟩⟩, ⟨.polynomial 108, [13, 7, 0, 66, 47], ⟨478, true, (3481/20000)⟩⟩, ⟨.polynomial 10, [22, 72, 20, 75, 45], ⟨14, true, (363357/1000000)⟩⟩, ⟨.polynomial 11, [0, 67, 21, 70, 41], ⟨17, true, (85699/500000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (85699/500000)⟩, ⟨14, true, (363357/1000000)⟩, ⟨478, true, (3481/20000)⟩, ⟨248, true, (15071/100000)⟩, ⟨358, true, (93303/1000000)⟩, ⟨389, true, (122293/1000000)⟩, ⟨138, true, (139567/1000000)⟩, ⟨269, true, (8421/50000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 13, [82, 68, 15, 71, 42], ⟨127, true, (749/3125)⟩⟩, ⟨.polynomial 82, [78, 10, 76, 75, 48], ⟨146, true, (274503/1000000)⟩⟩, ⟨.polynomial 14, [79, 70, 13, 73, 44], ⟨137, true, (68191/250000)⟩⟩, ⟨.polynomial 16, [11, 73, 88, 28, 62], ⟨129, true, (30453/250000)⟩⟩, ⟨.polynomial 84, [89, 14, 23, 74, 63], ⟨189, true, (25967/125000)⟩⟩, ⟨.polynomial 17, [30, 70, 17, 74, 50], ⟨279, true, (38839/250000)⟩⟩, ⟨.polynomial 23, [84, 6, 80, 33, 83, 92, 53], ⟨47, true, (110963/500000)⟩⟩, ⟨.polynomial 86, [18, 91, 16, 95, 82, 28, 64], ⟨356, true, (10493/62500)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (10493/62500)⟩, ⟨47, true, (110963/500000)⟩, ⟨279, true, (38839/250000)⟩, ⟨189, true, (25967/125000)⟩, ⟨129, true, (30453/250000)⟩, ⟨137, true, (68191/250000)⟩, ⟨146, true, (274503/1000000)⟩, ⟨127, true, (749/3125)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 87, [83, 22, 37, 23, 14, 88, 62], ⟨168, true, (125009/1000000)⟩⟩, ⟨.polynomial 103, [83, 101, 31, 90, 10, 89, 70], ⟨126, true, (79553/500000)⟩⟩, ⟨.polynomial 30, [47, 85, 90, 87, 91, 21, 63], ⟨456, true, (218633/1000000)⟩⟩, ⟨.polynomial 31, [92, 8, 44, 88, 27, 86, 64], ⟨467, true, (94137/500000)⟩⟩, ⟨.polynomial 32, [82, 44, 8, 51, 37, 87, 63], ⟨369, true, (17357/125000)⟩⟩, ⟨.polynomial 104, [16, 0, 23, 45, 38, 42, 62], ⟨346, true, (78463/500000)⟩⟩, ⟨.polynomial 89, [100, 24, 34, 86, 35, 83, 73], ⟨578, true, (70933/500000)⟩⟩, ⟨.polynomial 90, [109, 24, 16, 95, 108, 4, 66], ⟨56, true, (173957/1000000)⟩⟩]
def state71 : List Endpoint := [⟨56, true, (173957/1000000)⟩, ⟨578, true, (70933/500000)⟩, ⟨346, true, (78463/500000)⟩, ⟨369, true, (17357/125000)⟩, ⟨467, true, (94137/500000)⟩, ⟨456, true, (218633/1000000)⟩, ⟨126, true, (79553/500000)⟩, ⟨168, true, (125009/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 35, [110, 83, 41, 102, 24, 89, 75], ⟨257, true, (63767/500000)⟩⟩, ⟨.polynomial 36, [108, 85, 94, 103, 41, 90, 77], ⟨357, true, (172257/1000000)⟩⟩, ⟨.polynomial 105, [19, 83, 88, 38, 103, 20, 77], ⟨178, true, (201379/1000000)⟩⟩, ⟨.polynomial 91, [110, 85, 20, 57, 43, 88, 62], ⟨79, true, (15373/100000)⟩⟩, ⟨.polynomial 41, [97, 85, 26, 89, 96, 86, 66], ⟨379, true, (103933/1000000)⟩⟩, ⟨.polynomial 43, [14, 1, 90], ⟨49, true, (29291/62500)⟩⟩, ⟨.polynomial 44, [108, 22, 90], ⟨15, true, (178699/500000)⟩⟩, ⟨.polynomial 45, [109, 3, 90], ⟨59, true, (33973/100000)⟩⟩]
def state72 : List Endpoint := [⟨59, true, (33973/100000)⟩, ⟨15, true, (178699/500000)⟩, ⟨49, true, (29291/62500)⟩, ⟨379, true, (103933/1000000)⟩, ⟨79, true, (15373/100000)⟩, ⟨178, true, (201379/1000000)⟩, ⟨357, true, (172257/1000000)⟩, ⟨257, true, (63767/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 93, [56, 104, 16], ⟨235, true, (48793/125000)⟩⟩, ⟨.polynomial 47, [57, 32, 12], ⟨239, true, (109183/250000)⟩⟩, ⟨.polynomial 48, [107, 106, 15], ⟨245, true, (404633/1000000)⟩⟩, ⟨.polynomial 106, [108, 60, 15], ⟨247, true, (6014/15625)⟩⟩, ⟨.polynomial 49, [11, 27, 96], ⟨125, true, (230107/500000)⟩⟩, ⟨.polynomial 51, [12, 23, 96], ⟨259, true, (37589/100000)⟩⟩, ⟨.polynomial 53, [109, 37, 64], ⟨289, true, (111577/250000)⟩⟩, ⟨.polynomial 54, [72, 10, 100], ⟨349, true, (431217/1000000)⟩⟩]
def state73 : List Endpoint := [⟨349, true, (431217/1000000)⟩, ⟨289, true, (111577/250000)⟩, ⟨259, true, (37589/100000)⟩, ⟨125, true, (230107/500000)⟩, ⟨247, true, (6014/15625)⟩, ⟨245, true, (404633/1000000)⟩, ⟨239, true, (109183/250000)⟩, ⟨235, true, (48793/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 94, [14, 29, 100], ⟨135, true, (538021/1000000)⟩⟩, ⟨.polynomial 55, [35, 102, 98], ⟨489, true, (7201/20000)⟩⟩, ⟨.polynomial 56, [102, 19, 15], ⟨158, true, (87249/200000)⟩⟩, ⟨.polynomial 96, [10, 87], ⟨234, true, (160523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [100, 22, 123, 125, 122, 18, 109], ⟨567, true, (637/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [100, 112, 68, 126, 57, 63, 18], ⟨678, true, (163333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [101, 113, 69, 127, 18, 17, 104], ⟨679, true, (20893/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 114, 70, 128, 58, 44, 34], ⟨689, true, (92503/500000)⟩⟩]
def state74 : List Endpoint := [⟨689, true, (92503/500000)⟩, ⟨679, true, (20893/200000)⟩, ⟨678, true, (163333/1000000)⟩, ⟨567, true, (637/6250)⟩, ⟨234, true, (160523/1000000)⟩, ⟨158, true, (87249/200000)⟩, ⟨489, true, (7201/20000)⟩, ⟨135, true, (538021/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨689, true, (92503/500000)⟩, ⟨679, true, (20893/200000)⟩, ⟨678, true, (163333/1000000)⟩, ⟨567, true, (637/6250)⟩, ⟨234, true, (160523/1000000)⟩, ⟨158, true, (87249/200000)⟩, ⟨489, true, (7201/20000)⟩, ⟨135, true, (538021/1000000)⟩, ⟨349, true, (431217/1000000)⟩, ⟨289, true, (111577/250000)⟩, ⟨259, true, (37589/100000)⟩, ⟨125, true, (230107/500000)⟩, ⟨247, true, (6014/15625)⟩, ⟨245, true, (404633/1000000)⟩, ⟨239, true, (109183/250000)⟩, ⟨59, true, (33973/100000)⟩, ⟨15, true, (178699/500000)⟩, ⟨49, true, (29291/62500)⟩, ⟨379, true, (103933/1000000)⟩, ⟨79, true, (15373/100000)⟩, ⟨357, true, (172257/1000000)⟩, ⟨257, true, (63767/500000)⟩, ⟨56, true, (173957/1000000)⟩, ⟨578, true, (70933/500000)⟩, ⟨346, true, (78463/500000)⟩, ⟨369, true, (17357/125000)⟩, ⟨467, true, (94137/500000)⟩, ⟨456, true, (218633/1000000)⟩, ⟨126, true, (79553/500000)⟩, ⟨168, true, (125009/1000000)⟩, ⟨356, true, (10493/62500)⟩, ⟨279, true, (38839/250000)⟩, ⟨129, true, (30453/250000)⟩, ⟨146, true, (274503/1000000)⟩, ⟨14, true, (363357/1000000)⟩, ⟨248, true, (15071/100000)⟩, ⟨358, true, (93303/1000000)⟩, ⟨138, true, (139567/1000000)⟩, ⟨269, true, (8421/50000)⟩, ⟨29, true, (28657/250000)⟩, ⟨156, true, (176251/500000)⟩, ⟨258, true, (7759/20000)⟩, ⟨48, true, (2203/6250)⟩, ⟨13, true, (180769/500000)⟩, ⟨249, true, (714929/1000000)⟩, ⟨37, true, (20917/50000)⟩, ⟨27, true, (160161/1000000)⟩, ⟨69, true, (10201/50000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (69002234737/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 41, 43, 44, 46, 47, 48, 49, 54, 63, 64, 65, 67, 68, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 25, 47, 96, 42, 83, 6], ⟨468, true, (83283/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [67, 75, 20, 94, 100, 88, 39], ⟨267, true, (103627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 2, 49, 93, 104, 92, 16], ⟨236, true, (129471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [65, 33, 90, 0, 49, 48, 96], ⟨67, true, (37039/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [65, 86, 32, 1, 45, 40, 9], ⟨568, true, (202097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 32, 92, 93, 105, 39, 21], ⟨16, true, (175569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [66, 33, 93, 94, 45, 23, 21], ⟨69, true, (204049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 34, 94, 95, 51, 17], ⟨269, true, (168429/1000000)⟩⟩]
def state75 : List Endpoint := [⟨269, true, (168429/1000000)⟩, ⟨69, true, (204049/1000000)⟩, ⟨16, true, (175569/1000000)⟩, ⟨568, true, (202097/1000000)⟩, ⟨67, true, (37039/250000)⟩, ⟨236, true, (129471/1000000)⟩, ⟨267, true, (103627/1000000)⟩, ⟨468, true, (83283/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 41, 36, 96, 98, 91, 45], ⟨368, true, (4897/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [57, 35, 7, 97, 41, 86, 82], ⟨169, true, (133971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [68, 86, 41, 22, 45, 16], ⟨478, true, (1741/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 86, 89, 91, 109, 108, 54], ⟨37, true, (41839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [62, 87, 90, 92, 46, 28], ⟨17, true, (171407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [63, 88, 91, 93, 102, 24], ⟨127, true, (239681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [64, 89, 92, 94, 98, 21], ⟨137, true, (272767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [68, 87, 91, 4, 59, 24], ⟨279, true, (155357/1000000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (155357/1000000)⟩, ⟨137, true, (272767/1000000)⟩, ⟨127, true, (239681/1000000)⟩, ⟨17, true, (171407/1000000)⟩, ⟨37, true, (41839/100000)⟩, ⟨478, true, (1741/10000)⟩, ⟨169, true, (133971/1000000)⟩, ⟨368, true, (4897/50000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [68, 88, 90, 39, 56, 45, 6], ⟨167, true, (78829/500000)⟩⟩, ⟨.polynomial 62, [15, 18], ⟨249, true, (357471/500000)⟩⟩, ⟨.polynomial 63, [114, 12, 100], ⟨13, true, (361569/1000000)⟩⟩, ⟨.polynomial 64, [113, 110, 18], ⟨48, true, (176283/500000)⟩⟩, ⟨.polynomial 65, [113, 7, 95], ⟨15, true, (357407/1000000)⟩⟩, ⟨.polynomial 66, [43, 112, 16], ⟨58, true, (234527/500000)⟩⟩, ⟨.polynomial 67, [18, 113, 24], ⟨78, true, (404489/1000000)⟩⟩, ⟨.polynomial 68, [114, 16, 23], ⟨89, true, (96411/200000)⟩⟩]
def state77 : List Endpoint := [⟨89, true, (96411/200000)⟩, ⟨78, true, (404489/1000000)⟩, ⟨58, true, (234527/500000)⟩, ⟨15, true, (357407/1000000)⟩, ⟨48, true, (176283/500000)⟩, ⟨13, true, (361569/1000000)⟩, ⟨249, true, (357471/500000)⟩, ⟨167, true, (78829/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨89, true, (96411/200000)⟩, ⟨78, true, (404489/1000000)⟩, ⟨58, true, (234527/500000)⟩, ⟨15, true, (357407/1000000)⟩, ⟨48, true, (176283/500000)⟩, ⟨13, true, (361569/1000000)⟩, ⟨249, true, (357471/500000)⟩, ⟨167, true, (78829/500000)⟩, ⟨279, true, (155357/1000000)⟩, ⟨137, true, (272767/1000000)⟩, ⟨127, true, (239681/1000000)⟩, ⟨37, true, (41839/100000)⟩, ⟨478, true, (1741/10000)⟩, ⟨368, true, (4897/50000)⟩, ⟨269, true, (168429/1000000)⟩, ⟨69, true, (204049/1000000)⟩, ⟨16, true, (175569/1000000)⟩, ⟨568, true, (202097/1000000)⟩, ⟨236, true, (129471/1000000)⟩, ⟨267, true, (103627/1000000)⟩, ⟨689, true, (92503/500000)⟩, ⟨567, true, (637/6250)⟩, ⟨234, true, (160523/1000000)⟩, ⟨349, true, (431217/1000000)⟩, ⟨245, true, (404633/1000000)⟩, ⟨379, true, (103933/1000000)⟩, ⟨357, true, (172257/1000000)⟩, ⟨257, true, (63767/500000)⟩, ⟨346, true, (78463/500000)⟩, ⟨369, true, (17357/125000)⟩, ⟨467, true, (94137/500000)⟩, ⟨126, true, (79553/500000)⟩, ⟨129, true, (30453/250000)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 27, 28, 32, 37, 42, 44, 45, 48, 49, 50, 52, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 69, [18, 31, 67], ⟨123, true, (381577/1000000)⟩⟩, ⟨.polynomial 70, [19, 15, 30], ⟨239, true, (109189/250000)⟩⟩, ⟨.polynomial 71, [75, 21, 32], ⟨247, true, (384901/1000000)⟩⟩, ⟨.polynomial 72, [30, 13, 63], ⟨125, true, (92043/200000)⟩⟩, ⟨.polynomial 73, [76, 75, 21], ⟨258, true, (388097/1000000)⟩⟩, ⟨.polynomial 74, [32, 13, 64], ⟨259, true, (375891/1000000)⟩⟩, ⟨.polynomial 76, [77, 20, 26], ⟨289, true, (89287/200000)⟩⟩, ⟨.polynomial 98, [33, 16, 67], ⟨135, true, (67253/125000)⟩⟩]
def state78 : List Endpoint := [⟨135, true, (67253/125000)⟩, ⟨289, true, (89287/200000)⟩, ⟨259, true, (375891/1000000)⟩, ⟨258, true, (388097/1000000)⟩, ⟨125, true, (92043/200000)⟩, ⟨247, true, (384901/1000000)⟩, ⟨239, true, (109189/250000)⟩, ⟨123, true, (381577/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 78, [20, 69, 65], ⟨489, true, (3601/10000)⟩⟩, ⟨.polynomial 79, [69, 30, 16], ⟨156, true, (176289/500000)⟩⟩, ⟨.polynomial 1, [94, 42, 93, 16, 54], ⟨29, true, (114633/1000000)⟩⟩, ⟨.polynomial 3, [84, 5, 17, 83, 56], ⟨269, true, (168431/1000000)⟩⟩, ⟨.polynomial 6, [11, 80, 86, 81, 60], ⟨138, true, (5583/40000)⟩⟩, ⟨.polynomial 80, [87, 36, 11, 81, 61], ⟨389, true, (122307/1000000)⟩⟩, ⟨.polynomial 107, [84, 1, 82, 6, 50], ⟨358, true, (93307/1000000)⟩⟩, ⟨.polynomial 101, [37, 6, 21, 83, 56], ⟨248, true, (150767/1000000)⟩⟩]
def state79 : List Endpoint := [⟨248, true, (150767/1000000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨389, true, (122307/1000000)⟩, ⟨138, true, (5583/40000)⟩, ⟨269, true, (168431/1000000)⟩, ⟨29, true, (114633/1000000)⟩, ⟨156, true, (176289/500000)⟩, ⟨489, true, (3601/10000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 108, [13, 7, 0, 77, 59], ⟨478, true, (17413/100000)⟩⟩, ⟨.polynomial 10, [22, 83, 20, 86, 57], ⟨14, true, (1817/5000)⟩⟩, ⟨.polynomial 11, [0, 78, 21, 81, 53], ⟨17, true, (8571/50000)⟩⟩, ⟨.polynomial 82, [88, 9, 86, 85, 59], ⟨146, true, (68639/250000)⟩⟩, ⟨.polynomial 14, [89, 80, 12, 83, 55], ⟨137, true, (4262/15625)⟩⟩, ⟨.polynomial 16, [10, 83, 97, 27, 73], ⟨129, true, (24363/200000)⟩⟩, ⟨.polynomial 84, [98, 13, 22, 84, 74], ⟨189, true, (207803/1000000)⟩⟩, ⟨.polynomial 17, [29, 80, 16, 84, 61], ⟨279, true, (9711/62500)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (9711/62500)⟩, ⟨189, true, (207803/1000000)⟩, ⟨129, true, (24363/200000)⟩, ⟨137, true, (4262/15625)⟩, ⟨146, true, (68639/250000)⟩, ⟨17, true, (8571/50000)⟩, ⟨14, true, (1817/5000)⟩, ⟨478, true, (17413/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 23, [94, 5, 90, 35, 93, 101, 64], ⟨47, true, (44389/200000)⟩⟩, ⟨.polynomial 86, [17, 100, 15, 104, 92, 27, 75], ⟨356, true, (20991/125000)⟩⟩, ⟨.polynomial 87, [93, 21, 39, 22, 13, 98, 73], ⟨168, true, (125031/1000000)⟩⟩, ⟨.polynomial 103, [93, 109, 30, 100, 9, 99, 81], ⟨126, true, (1989/12500)⟩⟩, ⟨.polynomial 30, [52, 95, 100, 97, 101, 20, 74], ⟨456, true, (109319/500000)⟩⟩, ⟨.polynomial 31, [102, 8, 48, 98, 26, 96, 75], ⟨467, true, (37657/200000)⟩⟩, ⟨.polynomial 32, [92, 48, 8, 58, 36, 97, 74], ⟨369, true, (434/3125)⟩⟩, ⟨.polynomial 104, [15, 0, 22, 49, 37, 44, 73], ⟨346, true, (156969/1000000)⟩⟩]
def state81 : List Endpoint := [⟨346, true, (156969/1000000)⟩, ⟨369, true, (434/3125)⟩, ⟨467, true, (37657/200000)⟩, ⟨456, true, (109319/500000)⟩, ⟨126, true, (1989/12500)⟩, ⟨168, true, (125031/1000000)⟩, ⟨356, true, (20991/125000)⟩, ⟨47, true, (44389/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 89, [109, 23, 33, 96, 34, 93, 84], ⟨578, true, (5677/40000)⟩⟩, ⟨.polynomial 90, [117, 23, 15, 105, 116, 4, 77], ⟨56, true, (173987/1000000)⟩⟩, ⟨.polynomial 35, [118, 93, 40, 111, 23, 99, 86], ⟨257, true, (7971/62500)⟩⟩, ⟨.polynomial 36, [116, 95, 104, 112, 40, 100, 88], ⟨357, true, (172261/1000000)⟩⟩, ⟨.polynomial 105, [18, 93, 98, 37, 112, 19, 88], ⟨178, true, (50361/250000)⟩⟩, ⟨.polynomial 91, [118, 95, 19, 62, 42, 98, 73], ⟨79, true, (76871/500000)⟩⟩, ⟨.polynomial 41, [107, 95, 25, 99, 106, 96, 77], ⟨379, true, (51967/500000)⟩⟩, ⟨.polynomial 43, [14, 1, 100], ⟨49, true, (468687/1000000)⟩⟩]
def state82 : List Endpoint := [⟨49, true, (468687/1000000)⟩, ⟨379, true, (51967/500000)⟩, ⟨79, true, (76871/500000)⟩, ⟨178, true, (50361/250000)⟩, ⟨357, true, (172261/1000000)⟩, ⟨257, true, (7971/62500)⟩, ⟨56, true, (173987/1000000)⟩, ⟨578, true, (5677/40000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨49, true, (468687/1000000)⟩, ⟨379, true, (51967/500000)⟩, ⟨79, true, (76871/500000)⟩, ⟨178, true, (50361/250000)⟩, ⟨357, true, (172261/1000000)⟩, ⟨257, true, (7971/62500)⟩, ⟨56, true, (173987/1000000)⟩, ⟨578, true, (5677/40000)⟩, ⟨346, true, (156969/1000000)⟩, ⟨369, true, (434/3125)⟩, ⟨467, true, (37657/200000)⟩, ⟨456, true, (109319/500000)⟩, ⟨126, true, (1989/12500)⟩, ⟨168, true, (125031/1000000)⟩, ⟨356, true, (20991/125000)⟩, ⟨279, true, (9711/62500)⟩, ⟨189, true, (207803/1000000)⟩, ⟨129, true, (24363/200000)⟩, ⟨137, true, (4262/15625)⟩, ⟨146, true, (68639/250000)⟩, ⟨17, true, (8571/50000)⟩, ⟨14, true, (1817/5000)⟩, ⟨478, true, (17413/100000)⟩, ⟨248, true, (150767/1000000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨389, true, (122307/1000000)⟩, ⟨138, true, (5583/40000)⟩, ⟨269, true, (168431/1000000)⟩, ⟨29, true, (114633/1000000)⟩, ⟨156, true, (176289/500000)⟩, ⟨258, true, (388097/1000000)⟩, ⟨89, true, (96411/200000)⟩, ⟨48, true, (176283/500000)⟩, ⟨249, true, (357471/500000)⟩, ⟨69, true, (204049/1000000)⟩, ⟨16, true, (175569/1000000)⟩, ⟨236, true, (129471/1000000)⟩, ⟨267, true, (103627/1000000)⟩, ⟨567, true, (637/6250)⟩, ⟨247, false, (602843/1000000)⟩, ⟨347, true, (58571/250000)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 40, 44, 46, 55, 56, 58, 59, 61, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 44, [79, 20, 64], ⟨15, true, (17871/50000)⟩⟩, ⟨.polynomial 45, [80, 3, 64], ⟨59, true, (169871/500000)⟩⟩, ⟨.polynomial 93, [38, 76, 16], ⟨235, true, (390399/1000000)⟩⟩, ⟨.polynomial 47, [39, 30, 12], ⟨239, true, (218391/500000)⟩⟩, ⟨.polynomial 48, [79, 78, 15], ⟨245, true, (202319/500000)⟩⟩, ⟨.polynomial 106, [80, 42, 15], ⟨247, true, (24057/62500)⟩⟩, ⟨.polynomial 51, [11, 21, 69], ⟨259, true, (46989/125000)⟩⟩, ⟨.polynomial 54, [47, 8, 72], ⟨349, true, (215609/500000)⟩⟩]
def state83 : List Endpoint := [⟨349, true, (215609/500000)⟩, ⟨259, true, (46989/125000)⟩, ⟨247, true, (24057/62500)⟩, ⟨245, true, (202319/500000)⟩, ⟨239, true, (218391/500000)⟩, ⟨235, true, (390399/1000000)⟩, ⟨59, true, (169871/500000)⟩, ⟨15, true, (17871/50000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 94, [12, 26, 72], ⟨135, true, (538029/1000000)⟩⟩, ⟨.polynomial 55, [31, 74, 70], ⟨489, true, (36013/100000)⟩⟩, ⟨.polynomial 56, [74, 17, 13], ⟨158, true, (436369/1000000)⟩⟩, ⟨.polynomial 96, [8, 61], ⟨234, true, (32109/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 82, 47, 94, 14, 13, 74], ⟨679, true, (104467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 83, 48, 95, 44, 38, 29], ⟨689, true, (92523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 23, 48, 96, 46, 85, 4], ⟨468, true, (166597/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [70, 78, 17, 94, 99, 89, 42], ⟨267, true, (103629/1000000)⟩⟩]
def state84 : List Endpoint := [⟨267, true, (103629/1000000)⟩, ⟨468, true, (166597/1000000)⟩, ⟨689, true, (92523/500000)⟩, ⟨679, true, (104467/1000000)⟩, ⟨234, true, (32109/200000)⟩, ⟨158, true, (436369/1000000)⟩, ⟨489, true, (36013/100000)⟩, ⟨135, true, (538029/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 2, 50, 93, 103, 92, 12], ⟨236, true, (32369/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [68, 87, 29, 0, 47, 41, 6], ⟨568, true, (202147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 29, 92, 93, 103, 39, 17], ⟨16, true, (175579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [69, 30, 93, 94, 47, 19, 17], ⟨69, true, (204059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 31, 94, 95, 53, 13], ⟨269, true, (33687/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 40, 33, 96, 97, 92, 47], ⟨368, true, (97941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,9, true⟩, [61, 32, 6, 97, 39, 88, 84], ⟨169, true, (133973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [71, 88, 38, 17, 46, 13], ⟨478, true, (43537/250000)⟩⟩]
def state85 : List Endpoint := [⟨478, true, (43537/250000)⟩, ⟨169, true, (133973/1000000)⟩, ⟨368, true, (97941/1000000)⟩, ⟨269, true, (33687/200000)⟩, ⟨69, true, (204059/1000000)⟩, ⟨16, true, (175579/1000000)⟩, ⟨568, true, (202147/1000000)⟩, ⟨236, true, (32369/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨478, true, (43537/250000)⟩, ⟨169, true, (133973/1000000)⟩, ⟨368, true, (97941/1000000)⟩, ⟨269, true, (33687/200000)⟩, ⟨69, true, (204059/1000000)⟩, ⟨16, true, (175579/1000000)⟩, ⟨568, true, (202147/1000000)⟩, ⟨236, true, (32369/250000)⟩, ⟨267, true, (103629/1000000)⟩, ⟨468, true, (166597/1000000)⟩, ⟨689, true, (92523/500000)⟩, ⟨679, true, (104467/1000000)⟩, ⟨234, true, (32109/200000)⟩, ⟨135, true, (538029/1000000)⟩, ⟨349, true, (215609/500000)⟩, ⟨245, true, (202319/500000)⟩, ⟨15, true, (17871/50000)⟩, ⟨379, true, (51967/500000)⟩, ⟨357, true, (172261/1000000)⟩, ⟨56, true, (173987/1000000)⟩, ⟨578, true, (5677/40000)⟩, ⟨346, true, (156969/1000000)⟩, ⟨369, true, (434/3125)⟩, ⟨467, true, (37657/200000)⟩, ⟨168, true, (125031/1000000)⟩, ⟨129, true, (24363/200000)⟩, ⟨14, true, (1817/5000)⟩, ⟨156, true, (176289/500000)⟩, ⟨567, true, (637/6250)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨49, false, (101856630503/126002000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (212962918298801/502000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 23, 25, 28, 30, 31, 32, 33, 34, 37, 41, 45, 53, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 51, 54, 55, 26, 16], ⟨17, true, (171423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [30, 52, 55, 56, 60, 14], ⟨137, true, (272769/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [33, 50, 52, 22, 29, 26, 3], ⟨167, true, (39421/250000)⟩⟩, ⟨.polynomial 62, [11, 14], ⟨249, true, (357473/500000)⟩⟩, ⟨.polynomial 63, [73, 9, 61], ⟨13, true, (361579/1000000)⟩⟩, ⟨.polynomial 64, [72, 69, 14], ⟨48, true, (352597/1000000)⟩⟩, ⟨.polynomial 65, [72, 5, 57], ⟨15, true, (357423/1000000)⟩⟩, ⟨.polynomial 66, [26, 71, 13], ⟨58, true, (234567/500000)⟩⟩]
def state86 : List Endpoint := [⟨58, true, (234567/500000)⟩, ⟨15, true, (357423/1000000)⟩, ⟨48, true, (352597/1000000)⟩, ⟨13, true, (361579/1000000)⟩, ⟨249, true, (357473/500000)⟩, ⟨167, true, (39421/250000)⟩, ⟨137, true, (272769/1000000)⟩, ⟨17, true, (171423/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 68, [72, 12, 18], ⟨89, true, (96421/200000)⟩⟩, ⟨.polynomial 70, [16, 12, 31], ⟨239, true, (436791/1000000)⟩⟩, ⟨.polynomial 71, [72, 18, 33], ⟨247, true, (192457/500000)⟩⟩, ⟨.polynomial 76, [71, 14, 21], ⟨289, true, (446481/1000000)⟩⟩, ⟨.polynomial 98, [30, 10, 63], ⟨135, true, (53803/100000)⟩⟩, ⟨.polynomial 78, [13, 65, 61], ⟨489, true, (90037/250000)⟩⟩, ⟨.polynomial 79, [65, 42, 11], ⟨156, true, (88151/250000)⟩⟩, ⟨.polynomial 1, [88, 40, 87, 11, 52], ⟨29, true, (57317/500000)⟩⟩]
def state87 : List Endpoint := [⟨29, true, (57317/500000)⟩, ⟨156, true, (88151/250000)⟩, ⟨489, true, (90037/250000)⟩, ⟨135, true, (53803/100000)⟩, ⟨289, true, (446481/1000000)⟩, ⟨247, true, (192457/500000)⟩, ⟨239, true, (436791/1000000)⟩, ⟨89, true, (96421/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 80, [79, 30, 6, 74, 56], ⟨389, true, (15289/125000)⟩⟩, ⟨.polynomial 101, [29, 3, 13, 75, 51], ⟨248, true, (75393/500000)⟩⟩, ⟨.polynomial 108, [7, 4, 0, 70, 54], ⟨478, true, (87079/500000)⟩⟩, ⟨.polynomial 10, [14, 75, 12, 78, 52], ⟨14, true, (181707/500000)⟩⟩, ⟨.polynomial 11, [0, 71, 13, 74, 49], ⟨17, true, (171427/1000000)⟩⟩, ⟨.polynomial 16, [5, 74, 86, 17, 64], ⟨129, true, (15227/125000)⟩⟩, ⟨.polynomial 84, [87, 8, 13, 75, 65], ⟨189, true, (103913/500000)⟩⟩, ⟨.polynomial 17, [19, 71, 11, 75, 55], ⟨279, true, (155383/1000000)⟩⟩]
def state88 : List Endpoint := [⟨279, true, (155383/1000000)⟩, ⟨189, true, (103913/500000)⟩, ⟨129, true, (15227/125000)⟩, ⟨17, true, (171427/1000000)⟩, ⟨14, true, (181707/500000)⟩, ⟨478, true, (87079/500000)⟩, ⟨248, true, (75393/500000)⟩, ⟨389, true, (15289/125000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 86, [11, 88, 9, 92, 81, 16, 66], ⟨356, true, (83971/500000)⟩⟩, ⟨.polynomial 30, [40, 82, 86, 84, 87, 12, 64], ⟨456, true, (218639/1000000)⟩⟩, ⟨.polynomial 31, [88, 24, 34, 85, 15, 83, 65], ⟨467, true, (2942/15625)⟩⟩, ⟨.polynomial 32, [80, 34, 5, 48, 23, 84, 64], ⟨369, true, (17361/125000)⟩⟩, ⟨.polynomial 104, [10, 0, 14, 35, 24, 30, 63], ⟨346, true, (156983/1000000)⟩⟩, ⟨.polynomial 35, [102, 79, 25, 95, 13, 84, 72], ⟨257, true, (127537/1000000)⟩⟩, ⟨.polynomial 36, [100, 81, 89, 96, 25, 85, 74], ⟨357, true, (86131/500000)⟩⟩, ⟨.polynomial 91, [101, 80, 11, 48, 26, 83, 61], ⟨79, true, (76873/500000)⟩⟩]
def state89 : List Endpoint := [⟨79, true, (76873/500000)⟩, ⟨357, true, (86131/500000)⟩, ⟨257, true, (127537/1000000)⟩, ⟨346, true, (156983/1000000)⟩, ⟨369, true, (17361/125000)⟩, ⟨467, true, (2942/15625)⟩, ⟨456, true, (218639/1000000)⟩, ⟨356, true, (83971/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨79, true, (76873/500000)⟩, ⟨357, true, (86131/500000)⟩, ⟨257, true, (127537/1000000)⟩, ⟨346, true, (156983/1000000)⟩, ⟨369, true, (17361/125000)⟩, ⟨467, true, (2942/15625)⟩, ⟨456, true, (218639/1000000)⟩, ⟨356, true, (83971/500000)⟩, ⟨279, true, (155383/1000000)⟩, ⟨189, true, (103913/500000)⟩, ⟨129, true, (15227/125000)⟩, ⟨17, true, (171427/1000000)⟩, ⟨14, true, (181707/500000)⟩, ⟨478, true, (87079/500000)⟩, ⟨248, true, (75393/500000)⟩, ⟨389, true, (15289/125000)⟩, ⟨89, true, (96421/200000)⟩, ⟨48, true, (352597/1000000)⟩, ⟨249, true, (357473/500000)⟩, ⟨137, true, (272769/1000000)⟩, ⟨269, true, (33687/200000)⟩, ⟨69, true, (204059/1000000)⟩, ⟨16, true, (175579/1000000)⟩, ⟨236, true, (32369/250000)⟩, ⟨267, true, (103629/1000000)⟩, ⟨379, true, (51967/500000)⟩, ⟨567, true, (637/6250)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 26, 28, 30, 35, 36, 37, 39, 40, 49, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 106] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 44, [58, 11, 43], ⟨15, true, (357427/1000000)⟩⟩, ⟨.polynomial 93, [24, 54, 8], ⟨235, true, (195209/500000)⟩⟩, ⟨.polynomial 47, [25, 22, 6], ⟨239, true, (436799/1000000)⟩⟩, ⟨.polynomial 48, [57, 56, 9], ⟨245, true, (404639/1000000)⟩⟩, ⟨.polynomial 106, [58, 28, 9], ⟨247, true, (384917/1000000)⟩⟩, ⟨.polynomial 51, [7, 13, 47], ⟨259, true, (4699/12500)⟩⟩, ⟨.polynomial 94, [7, 25, 49], ⟨135, true, (538031/1000000)⟩⟩, ⟨.polynomial 55, [20, 51, 47], ⟨489, true, (180079/500000)⟩⟩]
def state90 : List Endpoint := [⟨489, true, (180079/500000)⟩, ⟨135, true, (538031/1000000)⟩, ⟨259, true, (4699/12500)⟩, ⟨247, true, (384917/1000000)⟩, ⟨245, true, (404639/1000000)⟩, ⟨239, true, (436799/1000000)⟩, ⟨235, true, (195209/500000)⟩, ⟨15, true, (357427/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 96, [6, 42], ⟨234, true, (160553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 58, 31, 69, 9, 34, 50], ⟨679, true, (26117/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [49, 59, 32, 70, 26, 25, 19], ⟨689, true, (9253/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [49, 15, 32, 71, 28, 61, 3], ⟨468, true, (10413/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 1, 33, 68, 75, 67, 9], ⟨236, true, (64739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 19, 66, 67, 75, 25, 12], ⟨16, true, (87791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 20, 67, 68, 32, 8], ⟨269, true, (42109/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [47, 59, 23, 10, 29, 7], ⟨478, true, (43541/250000)⟩⟩]
def state91 : List Endpoint := [⟨478, true, (43541/250000)⟩, ⟨269, true, (42109/250000)⟩, ⟨16, true, (87791/500000)⟩, ⟨236, true, (64739/500000)⟩, ⟨468, true, (10413/62500)⟩, ⟨689, true, (9253/50000)⟩, ⟨679, true, (26117/250000)⟩, ⟨234, true, (160553/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [43, 59, 62, 63, 28, 15], ⟨17, true, (42857/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [44, 60, 63, 64, 68, 10], ⟨137, true, (27277/100000)⟩⟩, ⟨.polynomial 62, [42, 8], ⟨249, true, (714947/1000000)⟩⟩, ⟨.polynomial 63, [79, 5, 68], ⟨13, true, (180791/500000)⟩⟩, ⟨.polynomial 64, [79, 76, 8], ⟨48, true, (11019/31250)⟩⟩, ⟨.polynomial 65, [79, 4, 64], ⟨15, true, (89357/250000)⟩⟩, ⟨.polynomial 76, [74, 7, 11], ⟨289, true, (13953/31250)⟩⟩, ⟨.polynomial 98, [24, 5, 66], ⟨135, true, (33627/62500)⟩⟩]
def state92 : List Endpoint := [⟨135, true, (33627/62500)⟩, ⟨289, true, (13953/31250)⟩, ⟨15, true, (89357/250000)⟩, ⟨48, true, (11019/31250)⟩, ⟨13, true, (180791/500000)⟩, ⟨249, true, (714947/1000000)⟩, ⟨137, true, (27277/100000)⟩, ⟨17, true, (42857/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨135, true, (33627/62500)⟩, ⟨289, true, (13953/31250)⟩, ⟨15, true, (89357/250000)⟩, ⟨48, true, (11019/31250)⟩, ⟨13, true, (180791/500000)⟩, ⟨249, true, (714947/1000000)⟩, ⟨478, true, (43541/250000)⟩, ⟨236, true, (64739/500000)⟩, ⟨679, true, (26117/250000)⟩, ⟨234, true, (160553/1000000)⟩, ⟨259, true, (4699/12500)⟩, ⟨247, true, (384917/1000000)⟩, ⟨245, true, (404639/1000000)⟩, ⟨346, true, (156983/1000000)⟩, ⟨129, true, (15227/125000)⟩, ⟨267, true, (103629/1000000)⟩, ⟨379, true, (51967/500000)⟩, ⟨567, true, (637/6250)⟩, ⟨145, false, (391057/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (43794402571/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51938619837/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (75891763649315573/126002000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (293343164359823/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (61137920571807/100400000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 8, 11, 14, 15, 18, 19, 20, 27, 34, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 85, 86, 87] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 78, [6, 31, 28], ⟨489, true, (90041/250000)⟩⟩, ⟨.polynomial 3, [40, 11, 6, 39, 26], ⟨269, true, (168437/1000000)⟩⟩, ⟨.polynomial 101, [11, 1, 7, 38, 24], ⟨248, true, (150793/1000000)⟩⟩, ⟨.polynomial 108, [14, 2, 0, 34, 26], ⟨478, true, (174167/1000000)⟩⟩, ⟨.polynomial 10, [8, 38, 6, 41, 25], ⟨14, true, (363419/1000000)⟩⟩, ⟨.polynomial 11, [0, 35, 7, 38, 23], ⟨17, true, (171429/1000000)⟩⟩, ⟨.polynomial 17, [11, 34, 7, 37, 26], ⟨279, true, (31077/200000)⟩⟩, ⟨.polynomial 103, [41, 51, 9, 46, 2, 45, 34], ⟨126, true, (159127/1000000)⟩⟩]
def state93 : List Endpoint := [⟨126, true, (159127/1000000)⟩, ⟨279, true, (31077/200000)⟩, ⟨17, true, (171429/1000000)⟩, ⟨14, true, (363419/1000000)⟩, ⟨478, true, (174167/1000000)⟩, ⟨248, true, (150793/1000000)⟩, ⟨269, true, (168437/1000000)⟩, ⟨489, true, (90041/250000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 30, [20, 43, 46, 45, 47, 8, 34], ⟨456, true, (2733/12500)⟩⟩, ⟨.polynomial 32, [41, 16, 23, 22, 14, 44, 33], ⟨369, true, (138891/1000000)⟩⟩, ⟨.polynomial 44, [53, 4, 40], ⟨15, true, (357429/1000000)⟩⟩, ⟨.polynomial 109, [18, 3, 46], ⟨123, true, (76321/200000)⟩⟩, ⟨.polynomial 47, [19, 10, 2], ⟨239, true, (218403/500000)⟩⟩, ⟨.polynomial 48, [52, 51, 4], ⟨245, true, (2529/6250)⟩⟩, ⟨.polynomial 55, [10, 45, 42], ⟨489, true, (360167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [40, 6, 53, 54, 60, 10, 4], ⟨16, true, (5487/31250)⟩⟩]
def state94 : List Endpoint := [⟨16, true, (5487/31250)⟩, ⟨489, true, (360167/1000000)⟩, ⟨245, true, (2529/6250)⟩, ⟨239, true, (218403/500000)⟩, ⟨123, true, (76321/200000)⟩, ⟨15, true, (357429/1000000)⟩, ⟨369, true, (138891/1000000)⟩, ⟨456, true, (2733/12500)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-180791/500000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-218403/500000),[])]
def factor2 : Polynomial := [((3721/6250),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-714947/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-360167/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-5487/31250),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-171429/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-31077/200000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-637/6250),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-11019/31250),[])]
def factor29 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-357429/1000000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-76321/200000),[])]
def factor33 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-168437/1000000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-26117/250000),[])]
def factor36 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-51967/500000),[])]
def factor38 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [((-2697/5000),[]), (1,[(2,4,5)]), (1,[(2,5,1)]), (1,[(4,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation41
def factor41 : Polynomial := [((2303/5000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 5]), (-1,[1, 5]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), (1,[5, 6]), (-1,[5, 8])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-103629/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (180791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((180791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (218403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((218403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (2529/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((2529/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (714947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((714947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (360167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((360167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (5487/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((5487/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (171429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((171429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (31077/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((31077/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (637/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((637/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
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
  · have he := hb (⟨48, true, (11019/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((11019/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (357429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((357429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (76321/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((76321/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (168437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((168437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := hb (⟨679, true, (26117/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((26117/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (51967/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((51967/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation41.terms (by
      have hSpread := p.quad_spread (i := 1) (j := 4) (k := 5) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 2) (b := 4)
          (c := 5) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 4) (c := 5) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 2) (b := 4) (c := 5) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (4,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (4,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 4) (W 6) (W 7))
      norm_num [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨267, true, (103629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((103629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((133731/1000000),(293243/1000000)), ((151983/1000000),(113443/500000)), ((184553/250000),(84739/100000)), ((338882887/502000000),(743111/1000000)), ((679211/1000000),(404391/500000)), ((135013/200000),(372819/500000)), ((37863/100000),(108639/250000)), ((8139/31250),(316919/1000000)), ((21257/50000),(263361/500000)), ((153613/200000),(203217/250000)), ((858683/1000000),1), ((133731/1000000),(361211/1000000)), ((151983/1000000),(80193/250000)), ((190813/200000),1)]

def box0 : Box := [((31/251),(231981/500000)), ((31/251),(439689/1000000)), ((560311/1000000),(220/251)), ((338882887/502000000),(27067/31250)), ((529671/1000000),(411241/500000)), ((268019/500000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13651/50000),(161721/250000)), ((586423/1000000),(220/251)), ((728371/1000000),1), ((31/251),(515359/1000000)), ((31/251),(90703/250000)), ((97731/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(231981/500000)⟩, ⟨0,5,true,(268019/500000)⟩, ⟨1,1,false,(439689/1000000)⟩, ⟨1,2,true,(560311/1000000)⟩, ⟨2,4,false,(411241/500000)⟩, ⟨3,12,false,(90703/250000)⟩, ⟨4,10,true,(728371/1000000)⟩, ⟨5,3,false,(27067/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(430151/1000000)), ((31/251),(439689/1000000)), ((60391/100000),(220/251)), ((338882887/502000000),(27067/31250)), ((529671/1000000),(411241/500000)), ((268019/500000),(149431/200000)), ((152221/500000),(249019/500000)), ((43301/200000),(190767/500000)), ((13651/50000),(161721/250000)), ((586423/1000000),(866949/1000000)), ((728371/1000000),1), ((31/251),(496709/1000000)), ((31/251),(90703/250000)), ((52013/62500),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(496709/1000000)⟩, ⟨7,5,false,(149431/200000)⟩, ⟨7,13,true,(52013/62500)⟩, ⟨8,0,false,(430151/1000000)⟩, ⟨9,2,true,(60391/100000)⟩, ⟨9,6,false,(249019/500000)⟩, ⟨9,7,false,(190767/500000)⟩, ⟨10,9,false,(866949/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(430151/1000000)), ((31/251),(185299/500000)), ((60391/100000),(220/251)), ((338882887/502000000),(149431/200000)), ((529671/1000000),(411241/500000)), ((135013/200000),(149431/200000)), ((152221/500000),(249019/500000)), ((43301/200000),(190767/500000)), ((27889/100000),(295763/500000)), ((667811/1000000),(866949/1000000)), ((728371/1000000),1), ((31/251),(496709/1000000)), ((31/251),(90703/250000)), ((52013/62500),1)]
def cutGroup2 : List Cut := [⟨11,8,true,(859/3125)⟩, ⟨12,8,true,(27889/100000)⟩, ⟨13,8,false,(637303/1000000)⟩, ⟨14,9,true,(667811/1000000)⟩, ⟨15,8,false,(295763/500000)⟩, ⟨16,1,false,(185299/500000)⟩, ⟨17,3,false,(149431/200000)⟩, ⟨17,5,true,(135013/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(408249/1000000)), ((74561/500000),(185299/500000)), ((135013/200000),(425439/500000)), ((338882887/502000000),(149431/200000)), ((135013/200000),(411241/500000)), ((135013/200000),(149431/200000)), ((152221/500000),(249019/500000)), ((43301/200000),(190767/500000)), ((27889/100000),(295763/500000)), ((667811/1000000),(866949/1000000)), ((728371/1000000),1), ((31/251),(496709/1000000)), ((74561/500000),(90703/250000)), ((44241/50000),1)]
def cutGroup3 : List Cut := [⟨18,2,false,(425439/500000)⟩, ⟨19,12,true,(74561/500000)⟩, ⟨20,1,true,(74561/500000)⟩, ⟨21,4,true,(135013/200000)⟩, ⟨22,2,true,(156399/250000)⟩, ⟨23,0,false,(408249/1000000)⟩, ⟨24,13,true,(44241/50000)⟩, ⟨25,2,true,(135013/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33131/250000),(156291/500000)), ((15131/100000),(170067/500000)), ((135013/200000),(425439/500000)), ((338882887/502000000),(149431/200000)), ((135013/200000),(411241/500000)), ((135013/200000),(149431/200000)), ((152221/500000),(249019/500000)), ((43301/200000),(190767/500000)), ((27889/100000),(295763/500000)), ((667811/1000000),(866949/1000000)), ((728371/1000000),1), ((132939/1000000),(394547/1000000)), ((15131/100000),(90703/250000)), ((44241/50000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(33131/250000)⟩, ⟨27,1,true,(15131/100000)⟩, ⟨0,0,false,(80551/250000)⟩, ⟨28,11,false,(394547/1000000)⟩, ⟨29,0,false,(156291/500000)⟩, ⟨30,12,true,(15131/100000)⟩, ⟨31,11,true,(132939/1000000)⟩, ⟨32,1,false,(170067/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((33131/250000),(156291/500000)), ((15131/100000),(170067/500000)), ((135013/200000),(212147/250000)), ((338882887/502000000),(743111/1000000)), ((135013/200000),(809099/1000000)), ((135013/200000),(93209/125000)), ((152221/500000),(249019/500000)), ((43301/200000),(190767/500000)), ((27889/100000),(295763/500000)), ((667811/1000000),(866949/1000000)), ((857351/1000000),1), ((132939/1000000),(36191/100000)), ((15131/100000),(349429/1000000)), ((190813/200000),1)]
def cutGroup5 : List Cut := [⟨2,4,false,(809099/1000000)⟩, ⟨3,12,false,(349429/1000000)⟩, ⟨4,2,false,(212147/250000)⟩, ⟨4,10,true,(857351/1000000)⟩, ⟨5,3,false,(743111/1000000)⟩, ⟨6,11,false,(36191/100000)⟩, ⟨7,5,false,(93209/125000)⟩, ⟨7,13,true,(190813/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((33131/250000),(156291/500000)), ((15131/100000),(170067/500000)), ((135013/200000),(212147/250000)), ((338882887/502000000),(743111/1000000)), ((135013/200000),(809099/1000000)), ((135013/200000),(93209/125000)), ((319747/1000000),(238741/500000)), ((43301/200000),(368559/1000000)), ((80257/250000),(295763/500000)), ((667811/1000000),(830763/1000000)), ((857351/1000000),1), ((132939/1000000),(36191/100000)), ((15131/100000),(349429/1000000)), ((190813/200000),1)]
def cutGroup6 : List Cut := [⟨9,6,false,(238741/500000)⟩, ⟨9,7,false,(368559/1000000)⟩, ⟨33,6,true,(319747/1000000)⟩, ⟨10,9,false,(429309/500000)⟩, ⟨11,8,true,(69897/250000)⟩, ⟨34,9,false,(830763/1000000)⟩, ⟨12,8,true,(61339/200000)⟩, ⟨35,8,true,(80257/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1067/8000),(156291/500000)), ((15131/100000),(149901/500000)), ((135013/200000),(212147/250000)), ((338882887/502000000),(743111/1000000)), ((135013/200000),(809099/1000000)), ((135013/200000),(93209/125000)), ((181249/500000),(238741/500000)), ((28207/125000),(368559/1000000)), ((370589/1000000),(136011/250000)), ((153613/200000),(830763/1000000)), ((857351/1000000),1), ((132939/1000000),(36191/100000)), ((15131/100000),(349429/1000000)), ((190813/200000),1)]
def cutGroup7 : List Cut := [⟨14,9,true,(153613/200000)⟩, ⟨15,8,false,(136011/250000)⟩, ⟨36,7,true,(28207/125000)⟩, ⟨16,1,false,(149901/500000)⟩, ⟨16,6,true,(181249/500000)⟩, ⟨37,8,true,(327937/1000000)⟩, ⟨38,8,true,(370589/1000000)⟩, ⟨39,0,true,(1067/8000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((133699/1000000),(303911/1000000)), ((151967/1000000),(149901/500000)), ((135013/200000),(33899/40000)), ((338882887/502000000),(743111/1000000)), ((135013/200000),(809099/1000000)), ((135013/200000),(93209/125000)), ((181249/500000),(238741/500000)), ((126757/500000),(368559/1000000)), ((370589/1000000),(136011/250000)), ((153613/200000),(830763/1000000)), ((857351/1000000),1), ((1067/8000),(36191/100000)), ((151887/1000000),(349429/1000000)), ((190813/200000),1)]
def cutGroup8 : List Cut := [⟨40,11,true,(1067/8000)⟩, ⟨18,2,false,(33899/40000)⟩, ⟨19,12,true,(151887/1000000)⟩, ⟨20,1,true,(151887/1000000)⟩, ⟨41,7,true,(126757/500000)⟩, ⟨26,0,true,(133699/1000000)⟩, ⟨27,1,true,(151967/1000000)⟩, ⟨29,0,false,(303911/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133699/1000000),(303911/1000000)), ((151967/1000000),(149901/500000)), ((135013/200000),(84739/100000)), ((338882887/502000000),(743111/1000000)), ((135013/200000),(404391/500000)), ((135013/200000),(372819/500000)), ((181249/500000),(238741/500000)), ((126757/500000),(368559/1000000)), ((370589/1000000),(136011/250000)), ((153613/200000),(830763/1000000)), ((858683/1000000),1), ((26743/200000),(361211/1000000)), ((151967/1000000),(349113/1000000)), ((190813/200000),1)]
def cutGroup9 : List Cut := [⟨30,12,true,(151967/1000000)⟩, ⟨31,11,true,(26743/200000)⟩, ⟨2,4,false,(404391/500000)⟩, ⟨3,12,false,(349113/1000000)⟩, ⟨4,2,false,(84739/100000)⟩, ⟨4,10,true,(858683/1000000)⟩, ⟨6,11,false,(361211/1000000)⟩, ⟨7,5,false,(372819/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((133699/1000000),(303911/1000000)), ((151967/1000000),(253559/1000000)), ((184553/250000),(84739/100000)), ((338882887/502000000),(743111/1000000)), ((679211/1000000),(404391/500000)), ((135013/200000),(372819/500000)), ((45581/125000),(108639/250000)), ((126757/500000),(316919/1000000)), ((21257/50000),(136011/250000)), ((153613/200000),(203217/250000)), ((858683/1000000),1), ((26743/200000),(361211/1000000)), ((151967/1000000),(349113/1000000)), ((190813/200000),1)]
def cutGroup10 : List Cut := [⟨9,2,true,(184553/250000)⟩, ⟨9,6,false,(108639/250000)⟩, ⟨9,7,false,(316919/1000000)⟩, ⟨34,8,true,(21257/50000)⟩, ⟨34,9,false,(203217/250000)⟩, ⟨42,1,false,(253559/1000000)⟩, ⟨42,6,true,(45581/125000)⟩, ⟨15,4,true,(679211/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((133731/1000000),(293243/1000000)), ((151967/1000000),(113443/500000)), ((184553/250000),(84739/100000)), ((338882887/502000000),(743111/1000000)), ((679211/1000000),(404391/500000)), ((135013/200000),(372819/500000)), ((37863/100000),(108639/250000)), ((126757/500000),(316919/1000000)), ((21257/50000),(263361/500000)), ((153613/200000),(203217/250000)), ((858683/1000000),1), ((133731/1000000),(361211/1000000)), ((151983/1000000),(80193/250000)), ((190813/200000),1)]
def cutGroup11 : List Cut := [⟨15,8,false,(263361/500000)⟩, ⟨36,0,false,(293243/1000000)⟩, ⟨16,1,false,(113443/500000)⟩, ⟨16,6,true,(37863/100000)⟩, ⟨38,12,false,(80193/250000)⟩, ⟨39,0,true,(133731/1000000)⟩, ⟨40,11,true,(133731/1000000)⟩, ⟨19,12,true,(151983/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨20,1,true,(151983/1000000)⟩, ⟨41,7,true,(8139/31250)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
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
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  exact coordinate_bounds p hbox hs hstate94


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-118797156821/250000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-29733328413/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-60653108997/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-37192133853/100000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5713035729/50000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-185495187307/500000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1510318691/50000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3011315531/10000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-81990125697/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-376957101409/1000000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-103920453189/1000000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-17978938930791/50200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-25164113277633/62750000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-54627575459/200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1047946001/8000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-36146972007/500000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-182692978421/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-109233419409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨145, false, (163117195442773/502000000000000)⟩, ⟨127, false, (3187480347/7812500000)⟩, ⟨126, false, (258863466951/1000000000000)⟩, ⟨125, false, (41298110603/62500000000)⟩, ⟨124, false, (745253938959/1000000000000)⟩, ⟨245, false, (61758996813191/125500000000000)⟩, ⟨123, false, (259260942333/500000000000)⟩, ⟨15, false, (247449683637/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (26977173369/125000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (99202633869/1000000000000)⟩, ⟨456, true, (56687981393/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (84720704930121/125500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (3011315531/10000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (25394808491/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (338882669059631/502000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (163117195442773/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((163117195442773/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (3187480347/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((3187480347/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (258863466951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((258863466951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (41298110603/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((41298110603/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (745253938959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((745253938959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (61758996813191/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((61758996813191/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (259260942333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((259260942333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (247449683637/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((247449683637/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,7) false (26977173369/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 7 true
              [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8])] ((-26977173369/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (99202633869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-99202633869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (56687981393/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-56687981393/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (84720704930121/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-84720704930121/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (3011315531/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3011315531/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (25394808491/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-25394808491/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (338882669059631/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-338882669059631/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,7⟩
def clause : Clause := [[(-1,[24, 127]), (-1,[12, 247]), (1,[27, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(-1,[245, 157]), (1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(-1,[27, 457]), (1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,5,1⟩
def clause : Clause := [[(-1,[27, 157]), (-1,[57, 127]), (1,[17, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 6
def clause : Clause := [[(1,[245, 67]), (-1,[456, 27]), (-1,[256, 47]), (-1,[246, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 4 5 1 6
def clause : Clause := [[(-1,[145, 67]), (1,[156, 47]), (-1,[146, 57]), (-1,[456, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 21, 8], ⟨17, false, (3089/10000)⟩⟩, ⟨.polynomial 1, [20, 18, 13], ⟨245, true, (412751/1000000)⟩⟩, ⟨.polynomial 1, [7, 21, 19], ⟨456, false, (38263/125000)⟩⟩, ⟨.polynomial 2, [22, 18, 12], ⟨247, true, (401817/1000000)⟩⟩, ⟨.polynomial 3, [15, 14, 12], ⟨145, true, (142601/500000)⟩⟩, ⟨.polynomial 3, [5, 15, 13], ⟨457, false, (27787/200000)⟩⟩, ⟨.polynomial 4, [29, 24, 28, 4, 10], ⟨25, true, (241647/1000000)⟩⟩, ⟨.polynomial 5, [30, 23, 29, 3, 11], ⟨27, true, (40719/250000)⟩⟩]
def state0 : List Endpoint := [⟨27, true, (40719/250000)⟩, ⟨25, true, (241647/1000000)⟩, ⟨457, false, (27787/200000)⟩, ⟨145, true, (142601/500000)⟩, ⟨247, true, (401817/1000000)⟩, ⟨456, false, (38263/125000)⟩, ⟨245, true, (412751/1000000)⟩, ⟨17, false, (3089/10000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [28, 25, 27, 26, 10], ⟨245, true, (424993/1000000)⟩⟩, ⟨.polynomial 6, [29, 26, 28, 27, 14], ⟨126, true, (223561/1000000)⟩⟩, ⟨.polynomial 7, [3, 18, 31, 28, 17], ⟨257, true, (140851/1000000)⟩⟩, ⟨.polynomial 8, [2, 19, 0, 6, 5], ⟨125, true, (114723/200000)⟩⟩, ⟨.polynomial 8, [3, 20, 1, 7, 15], ⟨457, true, (120609/1000000)⟩⟩, ⟨.polynomial 8, [16, 7, 4, 21, 8], ⟨257, false, (45827/250000)⟩⟩, ⟨.polynomial 9, [34, 27, 4, 28, 20], ⟨146, true, (412131/1000000)⟩⟩, ⟨.polynomial 10, [3, 0, 5, 10, 19], ⟨156, true, (25173/62500)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (25173/62500)⟩, ⟨146, true, (412131/1000000)⟩, ⟨257, false, (45827/250000)⟩, ⟨457, true, (120609/1000000)⟩, ⟨125, true, (114723/200000)⟩, ⟨257, true, (140851/1000000)⟩, ⟨126, true, (223561/1000000)⟩, ⟨245, true, (424993/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 11, [36, 24, 4, 26, 16], ⟨127, true, (178693/500000)⟩⟩, ⟨.polynomial 12, [36, 1, 34, 2, 19], ⟨456, true, (146381/500000)⟩⟩, ⟨.polynomial 12, [20, 15, 35, 3, 37], ⟨156, false, (439903/1000000)⟩⟩, ⟨.polynomial 13, [11, 6, 40, 15, 5], ⟨47, true, (19439/62500)⟩⟩, ⟨.polynomial 14, [12, 28, 41, 3, 19], ⟨257, true, (78317/500000)⟩⟩, ⟨.polynomial 15, [1, 29, 42, 31, 15], ⟨17, true, (67611/250000)⟩⟩, ⟨.polynomial 15, [21, 16, 43, 32, 30], ⟨47, false, (184237/500000)⟩⟩, ⟨.polynomial 16, [19, 31, 2, 33, 24], ⟨457, true, (63647/500000)⟩⟩]
def state2 : List Endpoint := [⟨457, true, (63647/500000)⟩, ⟨47, false, (184237/500000)⟩, ⟨17, true, (67611/250000)⟩, ⟨257, true, (78317/500000)⟩, ⟨47, true, (19439/62500)⟩, ⟨156, false, (439903/1000000)⟩, ⟨456, true, (146381/500000)⟩, ⟨127, true, (178693/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 17, [32, 47, 34, 17, 0, 46, 24], ⟨27, true, (23181/125000)⟩⟩, ⟨.polynomial 18, [28, 2, 20, 0, 45, 46, 3], ⟨245, false, (7384/15625)⟩⟩, ⟨.polynomial 18, [17, 4, 21, 1, 46, 47, 29], ⟨47, true, (348999/1000000)⟩⟩, ⟨.polynomial 19, [9, 2, 44, 0, 46, 48, 1], ⟨67, true, (50467/250000)⟩⟩, ⟨.polynomial 20, [9, 5, 13, 49, 10, 6, 0], ⟨145, false, (110441/500000)⟩⟩]
def state3 : List Endpoint := [⟨145, false, (110441/500000)⟩, ⟨67, true, (50467/250000)⟩, ⟨47, true, (348999/1000000)⟩, ⟨245, false, (7384/15625)⟩, ⟨27, true, (23181/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 24) (u := 0) (low := (142601/500000)) (high := (110441/500000))
    hstate3 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(338882887/502000000),false⟩)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmppmmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmmh
