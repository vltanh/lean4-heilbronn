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

/-! The scalar contradiction of the BC/FS route Rmmppmmpmpmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmml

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

def splitBox : Box := [((31/251),(470329/1000000)), ((31/251),(220939/500000)), ((545223/1000000),(220/251)), ((473637/1000000),(338882887/502000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13651/50000),(161721/250000)), ((586423/1000000),(220/251)), ((715409/1000000),1), ((31/251),(515359/1000000)), ((31/251),(47869/100000)), ((97731/125000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((2051520111609/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1145293861837/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-26962752963/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-5061557082749723/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13946111510447/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-54753182459/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3268660791/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-28301180571/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-756520253667/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10014491/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht11 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (5409680089/7875125000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨149, false, (24857595773/50000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨138, false, (170578320594307/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨245, false, (171713929359823/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40936747519/63001000000)⟩, ⟨24, false, (140760187667531/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (4303860685672949/25200400000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11368953881473/62750000000000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22064252481/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78915771298801/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,8,9) false (72566072378751533/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((72566072378751533/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (24857595773/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((24857595773/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (305659907305783/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((305659907305783/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (130380059/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((130380059/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (170578320594307/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((170578320594307/251000000000000))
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
    cap_seed hs (3,4,9) true (93173894875999051/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((93173894875999051/126002000000000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,4,8) false (3045711757/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((3045711757/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107305369497/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107305369497/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (171713929359823/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((171713929359823/251000000000000))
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
    cap_seed hs (2,3,4) true (64048865643/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((64048865643/126002000000))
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
    cap_seed hs (0,4,9) true (52495630503/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52495630503/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (276882887/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((276882887/502000000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (40936747519/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((40936747519/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (140760187667531/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((140760187667531/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (4303860685672949/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-4303860685672949/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133429533/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133429533/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11368953881473/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11368953881473/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (120619941/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-120619941/251000000))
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (126227702037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-126227702037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (22064252481/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-22064252481/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2101204857/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2101204857/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (78915771298801/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-78915771298801/251000000000000))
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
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
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 2 4 5 6
def clause : Clause := [[(1,[245, 16]), (-1,[456, 12]), (-1,[256, 14]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 4 7 8 9
def clause : Clause := [[(-1,[478, 129]), (-1,[789, 124]), (1,[489, 127]), (-1,[479, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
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
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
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
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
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
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C65.terms (by
      have h := p.upper_area.1
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 64, 48], ⟨245, true, (71357/200000)⟩⟩, ⟨.polynomial 1, [56, 51, 43], ⟨349, true, (183589/500000)⟩⟩, ⟨.polynomial 2, [93, 63, 91, 68, 18], ⟨29, true, (21251/200000)⟩⟩, ⟨.polynomial 3, [70, 66, 69, 67, 20], ⟨269, true, (13227/100000)⟩⟩, ⟨.polynomial 4, [90, 58, 86, 61, 36], ⟨358, true, (18933/200000)⟩⟩, ⟨.polynomial 5, [91, 57, 89, 58, 35], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 6, [78, 60, 76, 62, 13], ⟨234, true, (51971/500000)⟩⟩, ⟨.polynomial 6, [79, 61, 77, 63, 28], ⟨138, true, (69483/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (69483/500000)⟩, ⟨234, true, (51971/500000)⟩, ⟨356, true, (9419/62500)⟩, ⟨358, true, (18933/200000)⟩, ⟨269, true, (13227/100000)⟩, ⟨29, true, (21251/200000)⟩, ⟨349, true, (183589/500000)⟩, ⟨245, true, (71357/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [78, 6, 77, 62, 29], ⟨389, true, (59111/500000)⟩⟩, ⟨.polynomial 8, [2, 50, 75, 63, 19], ⟨248, true, (126499/1000000)⟩⟩, ⟨.polynomial 9, [66, 51, 64, 53, 20], ⟨148, true, (216403/1000000)⟩⟩, ⟨.polynomial 10, [97, 50, 88, 64, 36], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 11, [97, 61, 90, 68, 21], ⟨14, true, (241777/1000000)⟩⟩, ⟨.polynomial 12, [88, 56, 87, 2, 41], ⟨189, true, (130103/1000000)⟩⟩, ⟨.polynomial 13, [70, 54, 66, 63, 23], ⟨146, true, (182571/1000000)⟩⟩, ⟨.polynomial 14, [12, 58, 89, 81, 41], ⟨129, true, (22607/200000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (22607/200000)⟩, ⟨146, true, (182571/1000000)⟩, ⟨189, true, (130103/1000000)⟩, ⟨14, true, (241777/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (216403/1000000)⟩, ⟨248, true, (126499/1000000)⟩, ⟨389, true, (59111/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [82, 50, 74, 58, 19], ⟨279, true, (78561/500000)⟩⟩, ⟨.polynomial 16, [69, 96, 68, 4, 9, 97, 49], ⟨168, true, (47213/500000)⟩⟩, ⟨.polynomial 17, [72, 94, 59, 104, 9, 99, 28], ⟨58, true, (294033/1000000)⟩⟩, ⟨.polynomial 18, [53, 100, 60, 96, 61, 0, 43], ⟨478, true, (8131/62500)⟩⟩, ⟨.polynomial 19, [68, 109, 84, 7, 87, 98, 37], ⟨16, true, (94011/1000000)⟩⟩, ⟨.polynomial 20, [1, 95, 55, 8, 63, 96, 24], ⟨17, true, (6569/62500)⟩⟩, ⟨.polynomial 21, [65, 110, 6, 102, 88, 1, 38], ⟨69, true, (119423/1000000)⟩⟩, ⟨.polynomial 22, [79, 96, 8, 105, 75, 102, 46], ⟨346, true, (2909/25000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (2909/25000)⟩, ⟨69, true, (119423/1000000)⟩, ⟨17, true, (6569/62500)⟩, ⟨16, true, (94011/1000000)⟩, ⟨478, true, (8131/62500)⟩, ⟨58, true, (294033/1000000)⟩, ⟨168, true, (47213/500000)⟩, ⟨279, true, (78561/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [109, 88, 76, 114, 108, 89, 44], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 24, [5, 9, 59, 93, 67, 87, 28], ⟨127, true, (76061/500000)⟩⟩, ⟨.polynomial 25, [79, 114, 104, 97, 111, 90, 57], ⟨126, true, (11561/100000)⟩⟩, ⟨.polynomial 26, [108, 10, 74, 24, 104, 93, 39], ⟨47, true, (42979/250000)⟩⟩, ⟨.polynomial 27, [84, 24, 80, 94, 4, 12, 46], ⟨146, true, (46899/250000)⟩⟩, ⟨.polynomial 28, [119, 81, 93, 114, 117, 82, 48], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 29, [110, 22, 103, 86, 109, 82, 60], ⟨468, true, (31653/250000)⟩⟩, ⟨.polynomial 30, [1, 23, 104, 84, 12, 83, 61], ⟨568, true, (72771/500000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (72771/500000)⟩, ⟨468, true, (31653/250000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨146, true, (46899/250000)⟩, ⟨47, true, (42979/250000)⟩, ⟨126, true, (11561/100000)⟩, ⟨127, true, (76061/500000)⟩, ⟨16, true, (97733/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 84, 96, 88, 99, 85, 51], ⟨456, true, (96449/500000)⟩⟩, ⟨.polynomial 32, [76, 104, 17, 9, 99, 85, 49], ⟨369, true, (1217/10000)⟩⟩, ⟨.polynomial 33, [24, 0, 75, 105, 100, 85, 45], ⟨346, true, (120803/1000000)⟩⟩, ⟨.polynomial 34, [121, 78, 113, 33, 120, 80, 44], ⟨49, true, (39713/125000)⟩⟩, ⟨.polynomial 35, [127, 73, 0, 100, 33, 3, 50], ⟨56, true, (145903/1000000)⟩⟩, ⟨.polynomial 36, [128, 73, 103, 114, 34, 84, 63], ⟨257, true, (15057/125000)⟩⟩, ⟨.polynomial 37, [27, 115, 113, 85, 117, 77, 66], ⟨578, true, (23911/250000)⟩⟩, ⟨.polynomial 38, [82, 99, 23, 8, 105, 21, 55], ⟨689, true, (62111/500000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (62111/500000)⟩, ⟨578, true, (23911/250000)⟩, ⟨257, true, (15057/125000)⟩, ⟨56, true, (145903/1000000)⟩, ⟨49, true, (39713/125000)⟩, ⟨346, true, (120803/1000000)⟩, ⟨369, true, (1217/10000)⟩, ⟨456, true, (96449/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [108, 74, 83, 99, 24, 20, 54], ⟨178, true, (3979/25000)⟩⟩, ⟨.polynomial 40, [28, 75, 116, 83, 120, 76, 46], ⟨79, true, (30539/250000)⟩⟩, ⟨.polynomial 41, [98, 76, 34, 84, 96, 77, 47], ⟨379, true, (108829/1000000)⟩⟩, ⟨.polynomial 42, [123, 116, 12], ⟨48, true, (78153/250000)⟩⟩, ⟨.polynomial 43, [16, 2, 86], ⟨49, true, (6048/15625)⟩⟩, ⟨.polynomial 44, [122, 23, 84], ⟨15, true, (9097/31250)⟩⟩, ⟨.polynomial 45, [123, 4, 82], ⟨59, true, (77039/250000)⟩⟩, ⟨.polynomial 46, [22, 120, 29], ⟨18, true, (285159/1000000)⟩⟩]
def state5 : List Endpoint := [⟨18, true, (285159/1000000)⟩, ⟨59, true, (77039/250000)⟩, ⟨15, true, (9097/31250)⟩, ⟨49, true, (6048/15625)⟩, ⟨48, true, (78153/250000)⟩, ⟨379, true, (108829/1000000)⟩, ⟨79, true, (30539/250000)⟩, ⟨178, true, (3979/25000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨18, true, (285159/1000000)⟩, ⟨59, true, (77039/250000)⟩, ⟨15, true, (9097/31250)⟩, ⟨49, true, (6048/15625)⟩, ⟨48, true, (78153/250000)⟩, ⟨379, true, (108829/1000000)⟩, ⟨79, true, (30539/250000)⟩, ⟨178, true, (3979/25000)⟩, ⟨689, true, (62111/500000)⟩, ⟨578, true, (23911/250000)⟩, ⟨257, true, (15057/125000)⟩, ⟨56, true, (145903/1000000)⟩, ⟨346, true, (120803/1000000)⟩, ⟨369, true, (1217/10000)⟩, ⟨456, true, (96449/500000)⟩, ⟨568, true, (72771/500000)⟩, ⟨146, true, (46899/250000)⟩, ⟨126, true, (11561/100000)⟩, ⟨127, true, (76061/500000)⟩, ⟨69, true, (119423/1000000)⟩, ⟨17, true, (6569/62500)⟩, ⟨478, true, (8131/62500)⟩, ⟨168, true, (47213/500000)⟩, ⟨279, true, (78561/500000)⟩, ⟨129, true, (22607/200000)⟩, ⟨189, true, (130103/1000000)⟩, ⟨14, true, (241777/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨389, true, (59111/500000)⟩, ⟨138, true, (69483/500000)⟩, ⟨356, true, (9419/62500)⟩, ⟨358, true, (18933/200000)⟩, ⟨269, true, (13227/100000)⟩, ⟨29, true, (21251/200000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨149, false, (24857595773/50000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨245, false, (171713929359823/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40936747519/63001000000)⟩, ⟨24, false, (140760187667531/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11368953881473/62750000000000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22064252481/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78915771298801/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 21, 22, 25, 26, 28, 30, 31, 32, 34, 35, 36, 39, 40, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 94, 95, 97, 100, 101, 102, 103, 104, 105, 107, 108, 112, 114, 115, 116, 118, 119, 121, 122, 125, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [92, 19, 8], ⟨89, true, (67329/200000)⟩⟩, ⟨.polynomial 48, [92, 33, 14], ⟨239, true, (34697/100000)⟩⟩, ⟨.polynomial 49, [90, 88, 16], ⟨245, true, (189449/500000)⟩⟩, ⟨.polynomial 50, [50, 26, 74], ⟨247, false, (626373/1000000)⟩⟩, ⟨.polynomial 51, [14, 22, 74], ⟨125, true, (182789/500000)⟩⟩, ⟨.polynomial 52, [91, 90, 20], ⟨258, true, (165771/500000)⟩⟩, ⟨.polynomial 53, [16, 29, 74], ⟨259, true, (185289/500000)⟩⟩, ⟨.polynomial 54, [24, 92, 29], ⟨128, true, (75759/250000)⟩⟩]
def state6 : List Endpoint := [⟨128, true, (75759/250000)⟩, ⟨259, true, (185289/500000)⟩, ⟨258, true, (165771/500000)⟩, ⟨125, true, (182789/500000)⟩, ⟨247, false, (626373/1000000)⟩, ⟨245, true, (189449/500000)⟩, ⟨239, true, (34697/100000)⟩, ⟨89, true, (67329/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [93, 40, 16], ⟨289, true, (87373/250000)⟩⟩, ⟨.polynomial 56, [90, 14, 80], ⟨349, true, (383007/1000000)⟩⟩, ⟨.polynomial 57, [31, 81, 76], ⟨489, true, (4939/15625)⟩⟩, ⟨.polynomial 58, [81, 20, 18], ⟨158, true, (86951/250000)⟩⟩, ⟨.polynomial 59, [117, 71], ⟨28, true, (64287/500000)⟩⟩, ⟨.polynomial 60, [17, 78], ⟨248, true, (141241/1000000)⟩⟩, ⟨.polynomial 61, [119, 10], ⟨27, true, (108171/1000000)⟩⟩, ⟨.polynomial 62, [17, 51], ⟨16, true, (107027/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (107027/1000000)⟩, ⟨27, true, (108171/1000000)⟩, ⟨248, true, (141241/1000000)⟩, ⟨28, true, (64287/500000)⟩, ⟨158, true, (86951/250000)⟩, ⟨489, true, (4939/15625)⟩, ⟨349, true, (383007/1000000)⟩, ⟨289, true, (87373/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [17, 51], ⟨69, true, (65221/500000)⟩⟩, ⟨.polynomial 64, [19], ⟨13, true, (9097/31250)⟩⟩, ⟨.polynomial 65, [95], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [83, 31, 114, 118, 21, 98, 96], ⟨156, true, (158701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 32, 115, 119, 114, 47, 96], ⟨567, true, (50629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 99, 5, 120, 20, 49, 46], ⟨689, true, (75337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 35, 5, 121, 26, 102, 11], ⟨468, true, (7519/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [82, 0, 115, 118, 116, 95, 48], ⟨169, true, (65309/500000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (65309/500000)⟩, ⟨468, true, (7519/50000)⟩, ⟨689, true, (75337/500000)⟩, ⟨567, true, (50629/500000)⟩, ⟨156, true, (158701/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9097/31250)⟩, ⟨69, true, (65221/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 94, 44, 118, 125, 107, 106], ⟨347, true, (100359/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [82, 95, 45, 119, 122, 56, 54], ⟨378, true, (49871/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [82, 94, 32, 120, 128, 112, 58], ⟨267, true, (98533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [83, 95, 33, 121, 31, 102, 16], ⟨478, true, (77691/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 6, 11, 120, 134, 118, 26], ⟨236, true, (119947/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [81, 59, 115, 0, 132, 11, 31], ⟨16, true, (4657/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 60, 116, 1, 15, 128, 124], ⟨67, true, (3719/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 109, 48, 2, 118, 21, 103], ⟨469, true, (355697/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (355697/1000000)⟩, ⟨67, true, (3719/31250)⟩, ⟨16, true, (4657/31250)⟩, ⟨236, true, (119947/1000000)⟩, ⟨478, true, (77691/500000)⟩, ⟨267, true, (98533/1000000)⟩, ⟨378, true, (49871/500000)⟩, ⟨347, true, (100359/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [83, 110, 49, 3, 26, 63, 20], ⟨568, true, (174049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [84, 111, 50, 4, 117, 7, 40], ⟨678, true, (679/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 112, 51, 5, 57, 39, 101], ⟨679, true, (13101/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [86, 113, 52, 6, 26, 63, 60], ⟨689, true, (152969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [86, 50, 122, 124, 69, 39, 37], ⟨69, true, (42969/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [87, 51, 123, 125, 126, 32], ⟨126, true, (23667/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 52, 124, 126, 125, 31], ⟨269, true, (1809/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 55, 1, 127, 129, 119, 68], ⟨368, true, (98019/1000000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (98019/1000000)⟩, ⟨269, true, (1809/12500)⟩, ⟨126, true, (23667/200000)⟩, ⟨69, true, (42969/250000)⟩, ⟨689, true, (152969/1000000)⟩, ⟨679, true, (13101/125000)⟩, ⟨678, true, (679/5000)⟩, ⟨568, true, (174049/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨368, true, (98019/1000000)⟩, ⟨269, true, (1809/12500)⟩, ⟨126, true, (23667/200000)⟩, ⟨69, true, (42969/250000)⟩, ⟨689, true, (152969/1000000)⟩, ⟨679, true, (13101/125000)⟩, ⟨678, true, (679/5000)⟩, ⟨568, true, (174049/1000000)⟩, ⟨469, true, (355697/1000000)⟩, ⟨67, true, (3719/31250)⟩, ⟨16, true, (4657/31250)⟩, ⟨236, true, (119947/1000000)⟩, ⟨478, true, (77691/500000)⟩, ⟨267, true, (98533/1000000)⟩, ⟨347, true, (100359/500000)⟩, ⟨169, true, (65309/500000)⟩, ⟨468, true, (7519/50000)⟩, ⟨567, true, (50629/500000)⟩, ⟨156, true, (158701/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (9097/31250)⟩, ⟨248, true, (141241/1000000)⟩, ⟨28, true, (64287/500000)⟩, ⟨289, true, (87373/250000)⟩, ⟨128, true, (75759/250000)⟩, ⟨245, true, (189449/500000)⟩, ⟨18, true, (285159/1000000)⟩, ⟨379, true, (108829/1000000)⟩, ⟨257, true, (15057/125000)⟩, ⟨56, true, (145903/1000000)⟩, ⟨369, true, (1217/10000)⟩, ⟨168, true, (47213/500000)⟩, ⟨129, true, (22607/200000)⟩, ⟨14, true, (241777/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨389, true, (59111/500000)⟩, ⟨138, true, (69483/500000)⟩, ⟨358, true, (18933/200000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨149, false, (24857595773/50000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨245, false, (171713929359823/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40936747519/63001000000)⟩, ⟨24, false, (140760187667531/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22064252481/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨34, true, (78915771298801/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 26, 27, 31, 32, 37, 40, 45, 50, 51, 53, 62, 64, 66, 67, 68, 69, 71, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 139, 140, 141, 142, 143, 144, 145, 146] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [43, 70, 27, 34, 80, 18, 15], ⟨167, true, (132961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 73, 76, 79, 104, 103, 102], ⟨27, true, (17593/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 74, 77, 80, 101, 100, 22], ⟨37, true, (339463/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [43, 72, 76, 78, 85, 39, 38], ⟨378, true, (26579/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [43, 72, 77, 16, 37, 30, 96], ⟨17, true, (29611/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [44, 73, 78, 17, 26, 54], ⟨247, false, (570609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [45, 74, 79, 18, 95, 30, 38], ⟨127, true, (103499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [46, 75, 80, 19, 94, 30], ⟨279, true, (84253/500000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (84253/500000)⟩, ⟨127, true, (103499/500000)⟩, ⟨247, false, (570609/1000000)⟩, ⟨17, true, (29611/200000)⟩, ⟨378, true, (26579/250000)⟩, ⟨37, true, (339463/1000000)⟩, ⟨27, true, (17593/125000)⟩, ⟨167, true, (132961/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [95, 75], ⟨49, true, (78483/200000)⟩⟩, ⟨.polynomial 67, [83, 48], ⟨189, true, (192127/1000000)⟩⟩, ⟨.polynomial 68, [23, 15], ⟨249, true, (710191/1000000)⟩⟩, ⟨.polynomial 69, [108, 21, 91], ⟨13, true, (20939/62500)⟩⟩, ⟨.polynomial 70, [106, 103, 28], ⟨48, true, (16819/50000)⟩⟩, ⟨.polynomial 71, [106, 8, 85], ⟨15, true, (66811/200000)⟩⟩, ⟨.polynomial 72, [43, 105, 21], ⟨58, true, (51619/125000)⟩⟩, ⟨.polynomial 73, [25, 106, 46], ⟨18, true, (6729/20000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (6729/20000)⟩, ⟨58, true, (51619/125000)⟩, ⟨15, true, (66811/200000)⟩, ⟨48, true, (16819/50000)⟩, ⟨13, true, (20939/62500)⟩, ⟨249, true, (710191/1000000)⟩, ⟨189, true, (192127/1000000)⟩, ⟨49, true, (78483/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [25, 107, 22], ⟨78, true, (10869/31250)⟩⟩, ⟨.polynomial 75, [28, 19, 97], ⟨123, true, (165641/500000)⟩⟩, ⟨.polynomial 76, [29, 19, 48], ⟨239, true, (386367/1000000)⟩⟩, ⟨.polynomial 77, [47, 12, 91], ⟨125, true, (210227/500000)⟩⟩, ⟨.polynomial 78, [106, 105, 27], ⟨258, true, (360049/1000000)⟩⟩, ⟨.polynomial 79, [34, 106, 27], ⟨278, true, (327333/1000000)⟩⟩, ⟨.polynomial 80, [107, 23, 26], ⟨289, true, (390689/1000000)⟩⟩, ⟨.polynomial 1, [37, 50, 96], ⟨349, true, (402547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (402547/1000000)⟩, ⟨289, true, (390689/1000000)⟩, ⟨278, true, (327333/1000000)⟩, ⟨258, true, (360049/1000000)⟩, ⟨125, true, (210227/500000)⟩, ⟨239, true, (386367/1000000)⟩, ⟨123, true, (165641/500000)⟩, ⟨78, true, (10869/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 81, [36, 97, 92], ⟨489, true, (170691/500000)⟩⟩, ⟨.polynomial 82, [97, 42, 24], ⟨156, true, (327219/1000000)⟩⟩, ⟨.polynomial 83, [43, 96, 31], ⟨569, true, (149533/500000)⟩⟩, ⟨.polynomial 2, [130, 59, 128, 16, 78], ⟨29, true, (114587/1000000)⟩⟩, ⟨.polynomial 84, [118, 17, 9, 49, 74], ⟨234, true, (68807/500000)⟩⟩, ⟨.polynomial 85, [117, 21, 18, 42, 23], ⟨269, true, (150099/1000000)⟩⟩, ⟨.polynomial 6, [12, 112, 120, 113, 85], ⟨138, true, (148531/1000000)⟩⟩, ⟨.polynomial 7, [121, 7, 12, 113, 86], ⟨389, true, (144337/1000000)⟩⟩]
def state14 : List Endpoint := [⟨389, true, (144337/1000000)⟩, ⟨138, true, (148531/1000000)⟩, ⟨269, true, (150099/1000000)⟩, ⟨234, true, (68807/500000)⟩, ⟨29, true, (114587/1000000)⟩, ⟨569, true, (149533/500000)⟩, ⟨156, true, (327219/1000000)⟩, ⟨489, true, (170691/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨389, true, (144337/1000000)⟩, ⟨138, true, (148531/1000000)⟩, ⟨269, true, (150099/1000000)⟩, ⟨234, true, (68807/500000)⟩, ⟨29, true, (114587/1000000)⟩, ⟨569, true, (149533/500000)⟩, ⟨156, true, (327219/1000000)⟩, ⟨489, true, (170691/500000)⟩, ⟨349, true, (402547/1000000)⟩, ⟨289, true, (390689/1000000)⟩, ⟨278, true, (327333/1000000)⟩, ⟨258, true, (360049/1000000)⟩, ⟨125, true, (210227/500000)⟩, ⟨78, true, (10869/31250)⟩, ⟨18, true, (6729/20000)⟩, ⟨58, true, (51619/125000)⟩, ⟨15, true, (66811/200000)⟩, ⟨48, true, (16819/50000)⟩, ⟨13, true, (20939/62500)⟩, ⟨249, true, (710191/1000000)⟩, ⟨189, true, (192127/1000000)⟩, ⟨49, true, (78483/200000)⟩, ⟨247, false, (570609/1000000)⟩, ⟨17, true, (29611/200000)⟩, ⟨378, true, (26579/250000)⟩, ⟨37, true, (339463/1000000)⟩, ⟨27, true, (17593/125000)⟩, ⟨368, true, (98019/1000000)⟩, ⟨69, true, (42969/250000)⟩, ⟨469, true, (355697/1000000)⟩, ⟨16, true, (4657/31250)⟩, ⟨236, true, (119947/1000000)⟩, ⟨347, true, (100359/500000)⟩, ⟨468, true, (7519/50000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨245, true, (189449/500000)⟩, ⟨369, true, (1217/10000)⟩, ⟨358, true, (18933/200000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨245, false, (171713929359823/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40936747519/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22064252481/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 32, 35, 40, 42, 43, 46, 48, 49, 51, 54, 57, 62, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [3, 7, 19, 81, 45], ⟨248, true, (152849/1000000)⟩⟩, ⟨.polynomial 11, [19, 79, 17, 83, 45], ⟨14, true, (57959/200000)⟩⟩, ⟨.polynomial 86, [20, 75, 92, 84, 64], ⟨139, true, (183487/1000000)⟩⟩, ⟨.polynomial 13, [85, 9, 82, 81, 47], ⟨146, true, (13063/62500)⟩⟩, ⟨.polynomial 14, [8, 77, 94, 23, 64], ⟨129, true, (1838/15625)⟩⟩, ⟨.polynomial 15, [24, 72, 14, 77, 46], ⟨279, true, (177773/1000000)⟩⟩, ⟨.polynomial 18, [73, 99, 13, 97, 78, 21, 64], ⟨478, true, (38911/250000)⟩⟩, ⟨.polynomial 87, [36, 101, 45, 24, 15, 96, 63], ⟨346, true, (127159/1000000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (127159/1000000)⟩, ⟨478, true, (38911/250000)⟩, ⟨279, true, (177773/1000000)⟩, ⟨129, true, (1838/15625)⟩, ⟨146, true, (13063/62500)⟩, ⟨139, true, (183487/1000000)⟩, ⟨14, true, (57959/200000)⟩, ⟨248, true, (152849/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 88, [88, 97, 14, 102, 87, 23, 65], ⟨356, true, (9817/62500)⟩⟩, ⟨.polynomial 89, [88, 20, 36, 21, 10, 94, 63], ⟨168, true, (23509/200000)⟩⟩, ⟨.polynomial 25, [90, 107, 26, 41, 28, 95, 75], ⟨126, true, (68833/500000)⟩⟩, ⟨.polynomial 26, [104, 5, 88, 15, 102, 30, 58], ⟨47, true, (3691/20000)⟩⟩, ⟨.polynomial 31, [49, 91, 97, 94, 98, 92, 65], ⟨456, true, (98007/500000)⟩⟩, ⟨.polynomial 90, [46, 10, 20, 92, 42, 14, 48], ⟨689, true, (7779/50000)⟩⟩, ⟨.polynomial 32, [87, 45, 9, 6, 33, 93, 65], ⟨369, true, (8401/62500)⟩⟩, ⟨.polynomial 33, [14, 0, 22, 46, 34, 42, 61], ⟨346, true, (149579/1000000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (149579/1000000)⟩, ⟨369, true, (8401/62500)⟩, ⟨689, true, (7779/50000)⟩, ⟨456, true, (98007/500000)⟩, ⟨47, true, (3691/20000)⟩, ⟨126, true, (68833/500000)⟩, ⟨168, true, (23509/200000)⟩, ⟨356, true, (9817/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [107, 23, 29, 91, 31, 88, 76], ⟨578, true, (123011/1000000)⟩⟩, ⟨.polynomial 35, [116, 22, 38, 102, 21, 4, 66], ⟨56, true, (162459/1000000)⟩⟩, ⟨.polynomial 36, [117, 87, 37, 109, 22, 95, 78], ⟨257, true, (123193/1000000)⟩⟩, ⟨.polynomial 39, [106, 86, 92, 29, 14, 12, 68], ⟨178, true, (5583/31250)⟩⟩, ⟨.polynomial 40, [18, 87, 34, 92, 37, 88, 62], ⟨79, true, (147029/1000000)⟩⟩, ⟨.polynomial 41, [103, 88, 22, 93, 102, 89, 63], ⟨379, true, (11029/100000)⟩⟩, ⟨.polynomial 92, [117, 114, 6], ⟨34, true, (335579/1000000)⟩⟩, ⟨.polynomial 43, [11, 2, 95], ⟨49, true, (424579/1000000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (424579/1000000)⟩, ⟨34, true, (335579/1000000)⟩, ⟨379, true, (11029/100000)⟩, ⟨79, true, (147029/1000000)⟩, ⟨178, true, (5583/31250)⟩, ⟨257, true, (123193/1000000)⟩, ⟨56, true, (162459/1000000)⟩, ⟨578, true, (123011/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [115, 3, 93], ⟨59, true, (333029/1000000)⟩⟩, ⟨.polynomial 46, [55, 114, 15], ⟨18, true, (359569/1000000)⟩⟩, ⟨.polynomial 47, [115, 54, 12], ⟨89, true, (52557/125000)⟩⟩, ⟨.polynomial 48, [58, 29, 12], ⟨239, true, (202231/500000)⟩⟩, ⟨.polynomial 49, [114, 113, 15], ⟨245, true, (191007/500000)⟩⟩, ⟨.polynomial 54, [18, 113, 19], ⟨128, true, (348211/1000000)⟩⟩, ⟨.polynomial 55, [114, 32, 16], ⟨289, true, (398679/1000000)⟩⟩, ⟨.polynomial 56, [63, 9, 103], ⟨349, true, (50501/125000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (50501/125000)⟩, ⟨289, true, (398679/1000000)⟩, ⟨128, true, (348211/1000000)⟩, ⟨245, true, (191007/500000)⟩, ⟨239, true, (202231/500000)⟩, ⟨89, true, (52557/125000)⟩, ⟨18, true, (359569/1000000)⟩, ⟨59, true, (333029/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [25, 104, 99], ⟨489, true, (85411/250000)⟩⟩, ⟨.polynomial 58, [104, 16, 13], ⟨158, true, (394667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [100, 18, 126, 129, 50, 114, 112], ⟨156, true, (13113/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 114, 65, 130, 8, 35, 55], ⟨689, true, (189979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [99, 21, 64, 131, 53, 117, 3], ⟨468, true, (160489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [98, 0, 126, 129, 127, 110, 57], ⟨169, true, (35269/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 109, 61, 129, 15, 121, 120], ⟨347, true, (101851/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [97, 108, 18, 130, 138, 10, 58], ⟨247, true, (90677/250000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (90677/250000)⟩, ⟨347, true, (101851/500000)⟩, ⟨169, true, (35269/250000)⟩, ⟨468, true, (160489/1000000)⟩, ⟨689, true, (189979/1000000)⟩, ⟨156, true, (13113/40000)⟩, ⟨158, true, (394667/1000000)⟩, ⟨489, true, (85411/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [98, 109, 19, 131, 137, 125, 42], ⟨267, true, (20209/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [99, 110, 20, 132, 58, 117, 8], ⟨478, true, (162331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [98, 6, 70, 131, 142, 130, 14], ⟨236, true, (126047/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [97, 34, 128, 0, 141, 61, 59], ⟨16, true, (163243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [98, 35, 129, 1, 70, 69, 135], ⟨67, true, (133399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [98, 124, 34, 2, 5, 6, 119], ⟨467, true, (9631/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [99, 125, 35, 3, 65, 14, 119], ⟨469, true, (182917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [100, 126, 36, 4, 58, 86, 13], ⟨568, true, (37871/200000)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (37871/200000)⟩, ⟨469, true, (182917/500000)⟩, ⟨467, true, (9631/62500)⟩, ⟨67, true, (133399/1000000)⟩, ⟨16, true, (163243/1000000)⟩, ⟨236, true, (126047/1000000)⟩, ⟨478, true, (162331/1000000)⟩, ⟨267, true, (20209/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨568, true, (37871/200000)⟩, ⟨469, true, (182917/500000)⟩, ⟨467, true, (9631/62500)⟩, ⟨67, true, (133399/1000000)⟩, ⟨16, true, (163243/1000000)⟩, ⟨236, true, (126047/1000000)⟩, ⟨478, true, (162331/1000000)⟩, ⟨267, true, (20209/200000)⟩, ⟨247, true, (90677/250000)⟩, ⟨347, true, (101851/500000)⟩, ⟨169, true, (35269/250000)⟩, ⟨468, true, (160489/1000000)⟩, ⟨689, true, (189979/1000000)⟩, ⟨156, true, (13113/40000)⟩, ⟨289, true, (398679/1000000)⟩, ⟨128, true, (348211/1000000)⟩, ⟨245, true, (191007/500000)⟩, ⟨18, true, (359569/1000000)⟩, ⟨59, true, (333029/1000000)⟩, ⟨49, true, (424579/1000000)⟩, ⟨34, true, (335579/1000000)⟩, ⟨379, true, (11029/100000)⟩, ⟨178, true, (5583/31250)⟩, ⟨257, true, (123193/1000000)⟩, ⟨56, true, (162459/1000000)⟩, ⟨578, true, (123011/1000000)⟩, ⟨346, true, (149579/1000000)⟩, ⟨369, true, (8401/62500)⟩, ⟨456, true, (98007/500000)⟩, ⟨126, true, (68833/500000)⟩, ⟨168, true, (23509/200000)⟩, ⟨279, true, (177773/1000000)⟩, ⟨129, true, (1838/15625)⟩, ⟨146, true, (13063/62500)⟩, ⟨14, true, (57959/200000)⟩, ⟨248, true, (152849/1000000)⟩, ⟨389, true, (144337/1000000)⟩, ⟨138, true, (148531/1000000)⟩, ⟨29, true, (114587/1000000)⟩, ⟨278, true, (327333/1000000)⟩, ⟨13, true, (20939/62500)⟩, ⟨249, true, (710191/1000000)⟩, ⟨247, false, (570609/1000000)⟩, ⟨378, true, (26579/250000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨245, false, (171713929359823/251000000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 42, 43, 44, 46, 47, 48, 49, 52, 58, 66, 67, 70, 72, 82, 83, 84, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 143, 144, 145, 146, 147, 148] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 83, 29, 5, 39, 43, 22], ⟨678, true, (6051/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 84, 30, 6, 32, 22, 73], ⟨679, true, (108551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [60, 30, 91, 92, 40, 21, 20], ⟨69, true, (93211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 36, 32, 93, 95, 88, 40], ⟨368, true, (12383/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [46, 6, 11, 94, 45, 35], ⟨269, true, (9671/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 81, 36, 13, 97, 90, 41], ⟨378, true, (28561/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 81, 84, 87, 26, 105, 46], ⟨37, true, (371447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [55, 78, 83, 13, 109, 53, 45], ⟨27, true, (28679/200000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (28679/200000)⟩, ⟨37, true, (371447/1000000)⟩, ⟨378, true, (28561/250000)⟩, ⟨269, true, (9671/62500)⟩, ⟨368, true, (12383/125000)⟩, ⟨69, true, (93211/500000)⟩, ⟨679, true, (108551/1000000)⟩, ⟨678, true, (6051/40000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [56, 79, 84, 14, 42, 25, 102], ⟨17, true, (6713/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [57, 80, 85, 15, 44, 64], ⟨247, false, (284367/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [58, 81, 86, 16, 101, 25, 42], ⟨127, true, (43481/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [59, 82, 87, 17, 52, 25], ⟨279, true, (179063/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [59, 83, 85, 37, 25, 42, 22], ⟨167, true, (150227/1000000)⟩⟩, ⟨.polynomial 68, [20, 11], ⟨249, true, (358223/500000)⟩⟩, ⟨.polynomial 69, [112, 18, 97], ⟨13, true, (349243/1000000)⟩⟩, ⟨.polynomial 70, [111, 108, 26], ⟨48, true, (346489/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (346489/1000000)⟩, ⟨13, true, (349243/1000000)⟩, ⟨249, true, (358223/500000)⟩, ⟨167, true, (150227/1000000)⟩, ⟨279, true, (179063/1000000)⟩, ⟨127, true, (43481/200000)⟩, ⟨247, false, (284367/500000)⟩, ⟨17, true, (6713/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [111, 7, 91], ⟨15, true, (14153/40000)⟩⟩, ⟨.polynomial 72, [41, 110, 17], ⟨58, true, (222407/500000)⟩⟩, ⟨.polynomial 73, [22, 111, 48], ⟨18, true, (93447/250000)⟩⟩, ⟨.polynomial 74, [22, 112, 18], ⟨78, true, (188837/500000)⟩⟩, ⟨.polynomial 93, [113, 17, 32], ⟨89, true, (469401/1000000)⟩⟩, ⟨.polynomial 75, [26, 50, 104], ⟨123, true, (356713/1000000)⟩⟩, ⟨.polynomial 76, [27, 17, 49], ⟨239, true, (415199/1000000)⟩⟩, ⟨.polynomial 77, [46, 12, 98], ⟨125, true, (216799/500000)⟩⟩]
def state23 : List Endpoint := [⟨125, true, (216799/500000)⟩, ⟨239, true, (415199/1000000)⟩, ⟨123, true, (356713/1000000)⟩, ⟨89, true, (469401/1000000)⟩, ⟨78, true, (188837/500000)⟩, ⟨18, true, (93447/250000)⟩, ⟨58, true, (222407/500000)⟩, ⟨15, true, (14153/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨125, true, (216799/500000)⟩, ⟨239, true, (415199/1000000)⟩, ⟨123, true, (356713/1000000)⟩, ⟨89, true, (469401/1000000)⟩, ⟨78, true, (188837/500000)⟩, ⟨18, true, (93447/250000)⟩, ⟨58, true, (222407/500000)⟩, ⟨15, true, (14153/40000)⟩, ⟨48, true, (346489/1000000)⟩, ⟨13, true, (349243/1000000)⟩, ⟨249, true, (358223/500000)⟩, ⟨167, true, (150227/1000000)⟩, ⟨279, true, (179063/1000000)⟩, ⟨247, false, (284367/500000)⟩, ⟨17, true, (6713/40000)⟩, ⟨27, true, (28679/200000)⟩, ⟨37, true, (371447/1000000)⟩, ⟨378, true, (28561/250000)⟩, ⟨269, true, (9671/62500)⟩, ⟨368, true, (12383/125000)⟩, ⟨69, true, (93211/500000)⟩, ⟨678, true, (6051/40000)⟩, ⟨568, true, (37871/200000)⟩, ⟨469, true, (182917/500000)⟩, ⟨16, true, (163243/1000000)⟩, ⟨236, true, (126047/1000000)⟩, ⟨478, true, (162331/1000000)⟩, ⟨267, true, (20209/200000)⟩, ⟨347, true, (101851/500000)⟩, ⟨689, true, (189979/1000000)⟩, ⟨245, true, (191007/500000)⟩, ⟨346, true, (149579/1000000)⟩, ⟨129, true, (1838/15625)⟩, ⟨248, true, (152849/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 33, 36, 40, 50, 56, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [78, 77, 22], ⟨258, true, (75071/200000)⟩⟩, ⟨.polynomial 79, [28, 78, 22], ⟨278, true, (8633/25000)⟩⟩, ⟨.polynomial 80, [79, 20, 31], ⟨289, true, (87543/200000)⟩⟩, ⟨.polynomial 81, [29, 68, 63], ⟨489, true, (348331/1000000)⟩⟩, ⟨.polynomial 82, [68, 38, 15], ⟨156, true, (68897/200000)⟩⟩, ⟨.polynomial 2, [96, 37, 95, 15, 52], ⟨29, true, (14597/125000)⟩⟩, ⟨.polynomial 84, [87, 16, 7, 39, 49], ⟨234, true, (148423/1000000)⟩⟩, ⟨.polynomial 85, [86, 19, 17, 34, 20], ⟨269, true, (156569/1000000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (156569/1000000)⟩, ⟨234, true, (148423/1000000)⟩, ⟨29, true, (14597/125000)⟩, ⟨156, true, (68897/200000)⟩, ⟨489, true, (348331/1000000)⟩, ⟨289, true, (87543/200000)⟩, ⟨278, true, (8633/25000)⟩, ⟨258, true, (75071/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [10, 82, 89, 83, 58], ⟨138, true, (4787/31250)⟩⟩, ⟨.polynomial 94, [85, 0, 83, 82, 44], ⟨358, true, (11851/125000)⟩⟩, ⟨.polynomial 8, [3, 6, 20, 84, 52], ⟨248, true, (160021/1000000)⟩⟩, ⟨.polynomial 11, [20, 82, 18, 86, 52], ⟨14, true, (305161/1000000)⟩⟩, ⟨.polynomial 13, [87, 7, 84, 83, 53], ⟨146, true, (109237/500000)⟩⟩, ⟨.polynomial 95, [94, 9, 10, 87, 59], ⟨389, true, (151213/1000000)⟩⟩, ⟨.polynomial 14, [8, 80, 97, 24, 69], ⟨129, true, (119063/1000000)⟩⟩, ⟨.polynomial 96, [98, 11, 18, 81, 70], ⟨189, true, (12253/62500)⟩⟩]
def state25 : List Endpoint := [⟨189, true, (12253/62500)⟩, ⟨129, true, (119063/1000000)⟩, ⟨389, true, (151213/1000000)⟩, ⟨146, true, (109237/500000)⟩, ⟨14, true, (305161/1000000)⟩, ⟨248, true, (160021/1000000)⟩, ⟨358, true, (11851/125000)⟩, ⟨138, true, (4787/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [26, 76, 13, 81, 54], ⟨279, true, (186377/1000000)⟩⟩, ⟨.polynomial 97, [93, 31, 88, 33, 92, 101, 58], ⟨47, true, (96437/500000)⟩⟩, ⟨.polynomial 88, [91, 100, 13, 104, 90, 24, 70], ⟨356, true, (8157/50000)⟩⟩, ⟨.polynomial 89, [91, 18, 38, 19, 10, 97, 68], ⟨168, true, (122323/1000000)⟩⟩, ⟨.polynomial 25, [93, 109, 27, 45, 29, 98, 79], ⟨126, true, (144343/1000000)⟩⟩, ⟨.polynomial 98, [95, 13, 17, 46, 7, 100, 63], ⟨268, true, (24521/250000)⟩⟩, ⟨.polynomial 31, [52, 94, 100, 97, 101, 95, 70], ⟨456, true, (196453/1000000)⟩⟩, ⟨.polynomial 32, [89, 48, 8, 54, 33, 95, 70], ⟨369, true, (28089/200000)⟩⟩]
def state26 : List Endpoint := [⟨369, true, (28089/200000)⟩, ⟨456, true, (196453/1000000)⟩, ⟨268, true, (24521/250000)⟩, ⟨126, true, (144343/1000000)⟩, ⟨168, true, (122323/1000000)⟩, ⟨356, true, (8157/50000)⟩, ⟨47, true, (96437/500000)⟩, ⟨279, true, (186377/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [13, 0, 20, 49, 34, 43, 67], ⟨346, true, (39177/250000)⟩⟩, ⟨.polynomial 91, [109, 21, 29, 93, 31, 90, 80], ⟨578, true, (32669/250000)⟩⟩, ⟨.polynomial 99, [117, 21, 14, 104, 116, 3, 73], ⟨56, true, (33527/200000)⟩⟩, ⟨.polynomial 36, [118, 89, 37, 111, 21, 97, 82], ⟨257, true, (15517/125000)⟩⟩, ⟨.polynomial 39, [108, 88, 94, 26, 13, 54, 73], ⟨178, true, (23193/125000)⟩⟩, ⟨.polynomial 40, [17, 89, 34, 94, 37, 90, 68], ⟨79, true, (156623/1000000)⟩⟩, ⟨.polynomial 41, [105, 90, 21, 95, 104, 91, 69], ⟨379, true, (111001/1000000)⟩⟩, ⟨.polynomial 92, [118, 116, 6], ⟨34, true, (85677/250000)⟩⟩]
def state27 : List Endpoint := [⟨34, true, (85677/250000)⟩, ⟨379, true, (111001/1000000)⟩, ⟨79, true, (156623/1000000)⟩, ⟨178, true, (23193/125000)⟩, ⟨257, true, (15517/125000)⟩, ⟨56, true, (33527/200000)⟩, ⟨578, true, (32669/250000)⟩, ⟨346, true, (39177/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 100, [119, 52, 8], ⟨39, true, (419867/1000000)⟩⟩, ⟨.polynomial 43, [15, 3, 98], ⟨49, true, (442497/1000000)⟩⟩, ⟨.polynomial 45, [118, 4, 96], ⟨59, true, (342623/1000000)⟩⟩, ⟨.polynomial 46, [59, 117, 15], ⟨18, true, (189283/500000)⟩⟩, ⟨.polynomial 48, [61, 28, 12], ⟨239, true, (423061/1000000)⟩⟩, ⟨.polynomial 49, [116, 115, 14], ⟨245, true, (382453/1000000)⟩⟩, ⟨.polynomial 52, [116, 16, 60], ⟨258, true, (380439/1000000)⟩⟩, ⟨.polynomial 54, [18, 17, 19], ⟨128, true, (1459/4000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (1459/4000)⟩, ⟨258, true, (380439/1000000)⟩, ⟨245, true, (382453/1000000)⟩, ⟨239, true, (423061/1000000)⟩, ⟨18, true, (189283/500000)⟩, ⟨59, true, (342623/1000000)⟩, ⟨49, true, (442497/1000000)⟩, ⟨39, true, (419867/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [18, 32, 69], ⟨289, true, (55579/125000)⟩⟩, ⟨.polynomial 56, [69, 10, 106], ⟨349, true, (407703/1000000)⟩⟩, ⟨.polynomial 58, [106, 16, 13], ⟨158, true, (20461/50000)⟩⟩, ⟨.polynomial 64, [50], ⟨13, true, (14153/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [102, 116, 68, 131, 48, 61, 15], ⟨678, true, (161411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [103, 117, 69, 132, 48, 31, 29], ⟨689, true, (202367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [103, 22, 66, 133, 54, 120, 42], ⟨468, true, (16473/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [103, 0, 129, 132, 130, 113, 31], ⟨169, true, (141737/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (141737/1000000)⟩, ⟨468, true, (16473/100000)⟩, ⟨689, true, (202367/1000000)⟩, ⟨678, true, (161411/1000000)⟩, ⟨13, true, (14153/40000)⟩, ⟨158, true, (20461/50000)⟩, ⟨349, true, (407703/1000000)⟩, ⟨289, true, (55579/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨169, true, (141737/1000000)⟩, ⟨468, true, (16473/100000)⟩, ⟨689, true, (202367/1000000)⟩, ⟨678, true, (161411/1000000)⟩, ⟨13, true, (14153/40000)⟩, ⟨158, true, (20461/50000)⟩, ⟨349, true, (407703/1000000)⟩, ⟨289, true, (55579/125000)⟩, ⟨128, true, (1459/4000)⟩, ⟨258, true, (380439/1000000)⟩, ⟨245, true, (382453/1000000)⟩, ⟨239, true, (423061/1000000)⟩, ⟨18, true, (189283/500000)⟩, ⟨59, true, (342623/1000000)⟩, ⟨49, true, (442497/1000000)⟩, ⟨39, true, (419867/1000000)⟩, ⟨34, true, (85677/250000)⟩, ⟨379, true, (111001/1000000)⟩, ⟨79, true, (156623/1000000)⟩, ⟨257, true, (15517/125000)⟩, ⟨56, true, (33527/200000)⟩, ⟨578, true, (32669/250000)⟩, ⟨346, true, (39177/250000)⟩, ⟨369, true, (28089/200000)⟩, ⟨456, true, (196453/1000000)⟩, ⟨268, true, (24521/250000)⟩, ⟨126, true, (144343/1000000)⟩, ⟨168, true, (122323/1000000)⟩, ⟨356, true, (8157/50000)⟩, ⟨279, true, (186377/1000000)⟩, ⟨129, true, (119063/1000000)⟩, ⟨389, true, (151213/1000000)⟩, ⟨146, true, (109237/500000)⟩, ⟨14, true, (305161/1000000)⟩, ⟨248, true, (160021/1000000)⟩, ⟨358, true, (11851/125000)⟩, ⟨138, true, (4787/31250)⟩, ⟨269, true, (156569/1000000)⟩, ⟨29, true, (14597/125000)⟩, ⟨156, true, (68897/200000)⟩, ⟨489, true, (348331/1000000)⟩, ⟨15, true, (14153/40000)⟩, ⟨48, true, (346489/1000000)⟩, ⟨249, true, (358223/500000)⟩, ⟨247, false, (284367/500000)⟩, ⟨17, true, (6713/40000)⟩, ⟨27, true, (28679/200000)⟩, ⟨37, true, (371447/1000000)⟩, ⟨69, true, (93211/500000)⟩, ⟨469, true, (182917/500000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 55, 56, 58, 61, 62, 63, 64, 68, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 45, 99, 16, 92, 91], ⟨347, true, (102353/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 79, 19, 100, 107, 11, 44], ⟨247, true, (365191/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 80, 20, 101, 106, 95, 39], ⟨267, true, (101957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [72, 81, 21, 102, 103, 27, 52], ⟨467, true, (31199/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [73, 82, 22, 103, 46, 89, 44], ⟨478, true, (82349/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 7, 53, 102, 112, 101, 16], ⟨236, true, (6401/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 34, 99, 0, 111, 10, 47], ⟨16, true, (84779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 35, 100, 1, 53, 54, 106], ⟨67, true, (34577/250000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (34577/250000)⟩, ⟨16, true, (84779/500000)⟩, ⟨236, true, (6401/50000)⟩, ⟨478, true, (82349/500000)⟩, ⟨467, true, (31199/200000)⟩, ⟨267, true, (101957/1000000)⟩, ⟨247, true, (365191/1000000)⟩, ⟨347, true, (102353/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [73, 36, 101, 2, 46, 23, 21], ⟨69, true, (192607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 97, 35, 3, 52, 15, 91], ⟨469, true, (368789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 98, 36, 4, 19, 45, 15], ⟨568, true, (49011/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 99, 37, 5, 40, 28, 88], ⟨679, true, (55047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 44, 38, 106, 108, 102, 48], ⟨368, true, (24893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [57, 9, 10, 107, 56, 42], ⟨269, true, (158913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 95, 43, 12, 110, 104, 45], ⟨378, true, (58627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 95, 98, 101, 31, 118, 19], ⟨37, true, (189823/500000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (189823/500000)⟩, ⟨378, true, (58627/500000)⟩, ⟨269, true, (158913/1000000)⟩, ⟨368, true, (24893/250000)⟩, ⟨679, true, (55047/500000)⟩, ⟨568, true, (49011/250000)⟩, ⟨469, true, (368789/1000000)⟩, ⟨69, true, (192607/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [70, 92, 97, 11, 122, 68, 54], ⟨27, true, (144877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [71, 93, 98, 12, 50, 29, 115], ⟨17, true, (86687/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [72, 94, 99, 13, 52, 79], ⟨247, false, (70947/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [73, 95, 100, 14, 114, 27, 49], ⟨127, true, (44209/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [74, 96, 101, 15, 63, 27], ⟨279, true, (93747/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [74, 97, 99, 42, 60, 48, 21], ⟨167, true, (156093/1000000)⟩⟩, ⟨.polynomial 68, [19, 10], ⟨249, true, (718901/1000000)⟩⟩, ⟨.polynomial 69, [125, 16, 111], ⟨13, true, (177779/500000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (177779/500000)⟩, ⟨249, true, (718901/1000000)⟩, ⟨167, true, (156093/1000000)⟩, ⟨279, true, (93747/500000)⟩, ⟨127, true, (44209/200000)⟩, ⟨247, false, (70947/125000)⟩, ⟨17, true, (86687/500000)⟩, ⟨27, true, (144877/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨13, true, (177779/500000)⟩, ⟨249, true, (718901/1000000)⟩, ⟨167, true, (156093/1000000)⟩, ⟨279, true, (93747/500000)⟩, ⟨127, true, (44209/200000)⟩, ⟨247, false, (70947/125000)⟩, ⟨17, true, (86687/500000)⟩, ⟨27, true, (144877/1000000)⟩, ⟨37, true, (189823/500000)⟩, ⟨378, true, (58627/500000)⟩, ⟨269, true, (158913/1000000)⟩, ⟨368, true, (24893/250000)⟩, ⟨679, true, (55047/500000)⟩, ⟨568, true, (49011/250000)⟩, ⟨469, true, (368789/1000000)⟩, ⟨69, true, (192607/1000000)⟩, ⟨67, true, (34577/250000)⟩, ⟨16, true, (84779/500000)⟩, ⟨236, true, (6401/50000)⟩, ⟨478, true, (82349/500000)⟩, ⟨267, true, (101957/1000000)⟩, ⟨347, true, (102353/500000)⟩, ⟨468, true, (16473/100000)⟩, ⟨689, true, (202367/1000000)⟩, ⟨678, true, (161411/1000000)⟩, ⟨245, true, (382453/1000000)⟩, ⟨49, true, (442497/1000000)⟩, ⟨257, true, (15517/125000)⟩, ⟨56, true, (33527/200000)⟩, ⟨346, true, (39177/250000)⟩, ⟨369, true, (28089/200000)⟩, ⟨268, true, (24521/250000)⟩, ⟨126, true, (144343/1000000)⟩, ⟨168, true, (122323/1000000)⟩, ⟨129, true, (119063/1000000)⟩, ⟨248, true, (160021/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 34, 38, 43, 44, 46, 47, 49, 50, 51, 54, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [86, 83, 22], ⟨48, true, (35073/100000)⟩⟩, ⟨.polynomial 71, [86, 7, 67], ⟨15, true, (179687/500000)⟩⟩, ⟨.polynomial 72, [30, 85, 15], ⟨58, true, (456679/1000000)⟩⟩, ⟨.polynomial 73, [20, 86, 36], ⟨18, true, (384881/1000000)⟩⟩, ⟨.polynomial 74, [20, 87, 28], ⟨78, true, (392719/1000000)⟩⟩, ⟨.polynomial 93, [88, 20, 28], ⟨89, true, (243987/500000)⟩⟩, ⟨.polynomial 75, [24, 38, 80], ⟨123, true, (365363/1000000)⟩⟩, ⟨.polynomial 76, [25, 17, 37], ⟨239, true, (213689/500000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (213689/500000)⟩, ⟨123, true, (365363/1000000)⟩, ⟨89, true, (243987/500000)⟩, ⟨78, true, (392719/1000000)⟩, ⟨18, true, (384881/1000000)⟩, ⟨58, true, (456679/1000000)⟩, ⟨15, true, (179687/500000)⟩, ⟨48, true, (35073/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 77, [35, 12, 74], ⟨125, true, (438181/1000000)⟩⟩, ⟨.polynomial 78, [88, 40, 22], ⟨258, true, (48391/125000)⟩⟩, ⟨.polynomial 79, [30, 41, 34], ⟨278, true, (90363/250000)⟩⟩, ⟨.polynomial 80, [42, 21, 34], ⟨289, true, (114841/250000)⟩⟩, ⟨.polynomial 81, [31, 79, 74], ⟨489, true, (175349/500000)⟩⟩, ⟨.polynomial 82, [79, 49, 15], ⟨156, true, (350351/1000000)⟩⟩, ⟨.polynomial 83, [50, 78, 26], ⟨569, true, (9511/31250)⟩⟩, ⟨.polynomial 2, [107, 49, 106, 16, 64], ⟨29, true, (117513/1000000)⟩⟩]
def state34 : List Endpoint := [⟨29, true, (117513/1000000)⟩, ⟨569, true, (9511/31250)⟩, ⟨156, true, (350351/1000000)⟩, ⟨489, true, (175349/500000)⟩, ⟨289, true, (114841/250000)⟩, ⟨278, true, (90363/250000)⟩, ⟨258, true, (48391/125000)⟩, ⟨125, true, (438181/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 84, [98, 17, 8, 51, 61], ⟨234, true, (2411/15625)⟩⟩, ⟨.polynomial 85, [97, 20, 18, 37, 22], ⟨269, true, (79931/500000)⟩⟩, ⟨.polynomial 6, [11, 94, 100, 95, 70], ⟨138, true, (154767/1000000)⟩⟩, ⟨.polynomial 94, [97, 0, 95, 94, 56], ⟨358, true, (2377/25000)⟩⟩, ⟨.polynomial 8, [3, 7, 21, 96, 64], ⟨248, true, (81797/500000)⟩⟩, ⟨.polynomial 11, [21, 94, 19, 98, 64], ⟨14, true, (310213/1000000)⟩⟩, ⟨.polynomial 13, [99, 8, 96, 95, 65], ⟨146, true, (22169/100000)⟩⟩, ⟨.polynomial 95, [105, 10, 11, 99, 71], ⟨389, true, (155833/1000000)⟩⟩]
def state35 : List Endpoint := [⟨389, true, (155833/1000000)⟩, ⟨146, true, (22169/100000)⟩, ⟨14, true, (310213/1000000)⟩, ⟨248, true, (81797/500000)⟩, ⟨358, true, (2377/25000)⟩, ⟨138, true, (154767/1000000)⟩, ⟨269, true, (79931/500000)⟩, ⟨234, true, (2411/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [8, 92, 108, 25, 81], ⟨129, true, (3737/31250)⟩⟩, ⟨.polynomial 96, [109, 12, 19, 93, 82], ⟨189, true, (202531/1000000)⟩⟩, ⟨.polynomial 15, [27, 88, 14, 93, 66], ⟨279, true, (190269/1000000)⟩⟩, ⟨.polynomial 88, [102, 110, 13, 114, 101, 24, 81], ⟨356, true, (16533/100000)⟩⟩, ⟨.polynomial 89, [102, 18, 39, 19, 9, 107, 79], ⟨168, true, (124871/1000000)⟩⟩, ⟨.polynomial 25, [104, 119, 27, 47, 29, 108, 90], ⟨126, true, (7331/50000)⟩⟩, ⟨.polynomial 98, [106, 12, 17, 48, 6, 110, 74], ⟨268, true, (50209/500000)⟩⟩, ⟨.polynomial 31, [56, 105, 110, 108, 111, 106, 81], ⟨456, true, (39303/200000)⟩⟩]
def state36 : List Endpoint := [⟨456, true, (39303/200000)⟩, ⟨268, true, (50209/500000)⟩, ⟨126, true, (7331/50000)⟩, ⟨168, true, (124871/1000000)⟩, ⟨356, true, (16533/100000)⟩, ⟨279, true, (190269/1000000)⟩, ⟨189, true, (202531/1000000)⟩, ⟨129, true, (3737/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [100, 50, 7, 61, 33, 106, 81], ⟨369, true, (35613/250000)⟩⟩, ⟨.polynomial 33, [12, 0, 20, 51, 34, 44, 78], ⟨346, true, (159479/1000000)⟩⟩, ⟨.polynomial 91, [119, 21, 29, 104, 31, 101, 91], ⟨578, true, (133943/1000000)⟩⟩, ⟨.polynomial 35, [127, 20, 61, 114, 19, 3, 82], ⟨56, true, (170177/1000000)⟩⟩, ⟨.polynomial 36, [128, 100, 37, 121, 20, 108, 93], ⟨257, true, (31123/250000)⟩⟩, ⟨.polynomial 39, [118, 99, 105, 26, 12, 56, 84], ⟨178, true, (95549/500000)⟩⟩, ⟨.polynomial 40, [16, 100, 34, 105, 37, 101, 79], ⟨79, true, (159737/1000000)⟩⟩, ⟨.polynomial 41, [116, 101, 20, 106, 115, 102, 80], ⟨379, true, (111243/1000000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (111243/1000000)⟩, ⟨79, true, (159737/1000000)⟩, ⟨178, true, (95549/500000)⟩, ⟨257, true, (31123/250000)⟩, ⟨56, true, (170177/1000000)⟩, ⟨578, true, (133943/1000000)⟩, ⟨346, true, (159479/1000000)⟩, ⟨369, true, (35613/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨379, true, (111243/1000000)⟩, ⟨79, true, (159737/1000000)⟩, ⟨178, true, (95549/500000)⟩, ⟨257, true, (31123/250000)⟩, ⟨56, true, (170177/1000000)⟩, ⟨578, true, (133943/1000000)⟩, ⟨346, true, (159479/1000000)⟩, ⟨369, true, (35613/250000)⟩, ⟨456, true, (39303/200000)⟩, ⟨268, true, (50209/500000)⟩, ⟨126, true, (7331/50000)⟩, ⟨168, true, (124871/1000000)⟩, ⟨356, true, (16533/100000)⟩, ⟨279, true, (190269/1000000)⟩, ⟨189, true, (202531/1000000)⟩, ⟨129, true, (3737/31250)⟩, ⟨389, true, (155833/1000000)⟩, ⟨146, true, (22169/100000)⟩, ⟨14, true, (310213/1000000)⟩, ⟨248, true, (81797/500000)⟩, ⟨358, true, (2377/25000)⟩, ⟨138, true, (154767/1000000)⟩, ⟨269, true, (79931/500000)⟩, ⟨29, true, (117513/1000000)⟩, ⟨156, true, (350351/1000000)⟩, ⟨489, true, (175349/500000)⟩, ⟨89, true, (243987/500000)⟩, ⟨78, true, (392719/1000000)⟩, ⟨15, true, (179687/500000)⟩, ⟨48, true, (35073/100000)⟩, ⟨249, true, (718901/1000000)⟩, ⟨247, false, (70947/125000)⟩, ⟨17, true, (86687/500000)⟩, ⟨27, true, (144877/1000000)⟩, ⟨37, true, (189823/500000)⟩, ⟨378, true, (58627/500000)⟩, ⟨568, true, (49011/250000)⟩, ⟨469, true, (368789/1000000)⟩, ⟨69, true, (192607/1000000)⟩, ⟨16, true, (84779/500000)⟩, ⟨236, true, (6401/50000)⟩, ⟨347, true, (102353/500000)⟩, ⟨689, true, (202367/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨145, false, (130380059/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 34, 35, 38, 39, 41, 45, 46, 47, 48, 49, 53, 54, 55, 57, 58, 61, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [95, 93, 6], ⟨34, true, (345479/1000000)⟩⟩, ⟨.polynomial 100, [96, 39, 8], ⟨39, true, (428059/1000000)⟩⟩, ⟨.polynomial 45, [94, 3, 73], ⟨59, true, (345737/1000000)⟩⟩, ⟨.polynomial 46, [42, 93, 14], ⟨18, true, (387429/1000000)⟩⟩, ⟨.polynomial 48, [44, 26, 11], ⟨239, true, (215167/500000)⟩⟩, ⟨.polynomial 49, [92, 91, 13], ⟨245, true, (76503/200000)⟩⟩, ⟨.polynomial 52, [92, 15, 42], ⟨258, true, (194731/500000)⟩⟩, ⟨.polynomial 54, [17, 16, 18], ⟨128, true, (371909/1000000)⟩⟩]
def state38 : List Endpoint := [⟨128, true, (371909/1000000)⟩, ⟨258, true, (194731/500000)⟩, ⟨245, true, (76503/200000)⟩, ⟨239, true, (215167/500000)⟩, ⟨18, true, (387429/1000000)⟩, ⟨59, true, (345737/1000000)⟩, ⟨39, true, (428059/1000000)⟩, ⟨34, true, (345479/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 55, [17, 30, 50], ⟨289, true, (462647/1000000)⟩⟩, ⟨.polynomial 56, [50, 9, 83], ⟨349, true, (408949/1000000)⟩⟩, ⟨.polynomial 58, [83, 15, 12], ⟨158, true, (418041/1000000)⟩⟩, ⟨.polynomial 64, [39], ⟨13, true, (179687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 93, 51, 107, 39, 47, 14], ⟨678, true, (6659/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 94, 52, 108, 39, 29, 27], ⟨689, true, (41843/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 21, 52, 109, 43, 97, 39], ⟨468, true, (166341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [80, 0, 105, 108, 106, 90, 29], ⟨169, true, (14283/100000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (14283/100000)⟩, ⟨468, true, (166341/1000000)⟩, ⟨689, true, (41843/200000)⟩, ⟨678, true, (6659/40000)⟩, ⟨13, true, (179687/500000)⟩, ⟨158, true, (418041/1000000)⟩, ⟨349, true, (408949/1000000)⟩, ⟨289, true, (462647/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [79, 89, 48, 108, 15, 101, 100], ⟨347, true, (205097/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 88, 18, 109, 116, 11, 47], ⟨247, true, (9151/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 89, 19, 110, 115, 104, 40], ⟨267, true, (102421/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 90, 20, 111, 112, 27, 56], ⟨467, true, (31383/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [82, 91, 21, 112, 49, 98, 45], ⟨478, true, (165629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 7, 59, 111, 121, 110, 16], ⟨236, true, (16099/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [80, 34, 108, 0, 120, 10, 50], ⟨16, true, (8573/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [81, 35, 109, 1, 56, 57, 115], ⟨67, true, (139793/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (139793/1000000)⟩, ⟨16, true, (8573/50000)⟩, ⟨236, true, (16099/125000)⟩, ⟨478, true, (165629/1000000)⟩, ⟨467, true, (31383/200000)⟩, ⟨267, true, (102421/1000000)⟩, ⟨247, true, (9151/25000)⟩, ⟨347, true, (205097/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [82, 36, 110, 2, 47, 22, 21], ⟨69, true, (194903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 106, 35, 3, 55, 15, 100], ⟨469, true, (73971/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [83, 107, 36, 4, 19, 46, 15], ⟨568, true, (39917/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 108, 37, 5, 40, 27, 97], ⟨679, true, (110759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 45, 38, 115, 117, 111, 49], ⟨368, true, (19949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [60, 9, 10, 116, 59, 42], ⟨269, true, (20113/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 104, 43, 12, 119, 113, 46], ⟨378, true, (2981/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [80, 104, 107, 110, 30, 127, 19], ⟨37, true, (191209/500000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (191209/500000)⟩, ⟨378, true, (2981/25000)⟩, ⟨269, true, (20113/125000)⟩, ⟨368, true, (19949/200000)⟩, ⟨679, true, (110759/1000000)⟩, ⟨568, true, (39917/200000)⟩, ⟨469, true, (73971/200000)⟩, ⟨69, true, (194903/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨37, true, (191209/500000)⟩, ⟨378, true, (2981/25000)⟩, ⟨269, true, (20113/125000)⟩, ⟨368, true, (19949/200000)⟩, ⟨679, true, (110759/1000000)⟩, ⟨568, true, (39917/200000)⟩, ⟨469, true, (73971/200000)⟩, ⟨69, true, (194903/1000000)⟩, ⟨67, true, (139793/1000000)⟩, ⟨16, true, (8573/50000)⟩, ⟨236, true, (16099/125000)⟩, ⟨478, true, (165629/1000000)⟩, ⟨267, true, (102421/1000000)⟩, ⟨347, true, (205097/1000000)⟩, ⟨169, true, (14283/100000)⟩, ⟨468, true, (166341/1000000)⟩, ⟨689, true, (41843/200000)⟩, ⟨678, true, (6659/40000)⟩, ⟨13, true, (179687/500000)⟩, ⟨289, true, (462647/1000000)⟩, ⟨128, true, (371909/1000000)⟩, ⟨245, true, (76503/200000)⟩, ⟨18, true, (387429/1000000)⟩, ⟨257, true, (31123/250000)⟩, ⟨56, true, (170177/1000000)⟩, ⟨578, true, (133943/1000000)⟩, ⟨346, true, (159479/1000000)⟩, ⟨369, true, (35613/250000)⟩, ⟨268, true, (50209/500000)⟩, ⟨126, true, (7331/50000)⟩, ⟨168, true, (124871/1000000)⟩, ⟨129, true, (3737/31250)⟩, ⟨14, true, (310213/1000000)⟩, ⟨248, true, (81797/500000)⟩, ⟨29, true, (117513/1000000)⟩, ⟨156, true, (350351/1000000)⟩, ⟨249, true, (718901/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 26, 28, 35, 36, 37, 38, 39, 41, 42, 43, 47, 50, 51, 55, 56, 62, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [41, 62, 67, 11, 91, 39, 34], ⟨27, true, (4543/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [42, 63, 68, 12, 33, 23, 85], ⟨17, true, (175621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [43, 64, 69, 13, 35, 49], ⟨247, false, (566999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [44, 65, 70, 14, 84, 23, 34], ⟨127, true, (222553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [45, 66, 71, 15, 40, 23], ⟨279, true, (190799/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 67, 69, 30, 40, 35, 19], ⟨167, true, (158899/1000000)⟩⟩, ⟨.polynomial 68, [18, 10], ⟨249, true, (72003/100000)⟩⟩, ⟨.polynomial 70, [93, 90, 22], ⟨48, true, (352341/1000000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (352341/1000000)⟩, ⟨249, true, (72003/100000)⟩, ⟨167, true, (158899/1000000)⟩, ⟨279, true, (190799/1000000)⟩, ⟨127, true, (222553/1000000)⟩, ⟨247, false, (566999/1000000)⟩, ⟨17, true, (175621/1000000)⟩, ⟨27, true, (4543/31250)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 71, [93, 6, 74], ⟨15, true, (361621/1000000)⟩⟩, ⟨.polynomial 72, [33, 92, 14], ⟨58, true, (231381/500000)⟩⟩, ⟨.polynomial 73, [19, 93, 40], ⟨18, true, (389331/1000000)⟩⟩, ⟨.polynomial 74, [19, 94, 28], ⟨78, true, (99817/250000)⟩⟩, ⟨.polynomial 93, [95, 19, 28], ⟨89, true, (248559/500000)⟩⟩, ⟨.polynomial 75, [23, 42, 87], ⟨123, true, (92103/250000)⟩⟩, ⟨.polynomial 76, [24, 16, 41], ⟨239, true, (108037/250000)⟩⟩, ⟨.polynomial 77, [38, 11, 81], ⟨125, true, (88009/200000)⟩⟩]
def state43 : List Endpoint := [⟨125, true, (88009/200000)⟩, ⟨239, true, (108037/250000)⟩, ⟨123, true, (92103/250000)⟩, ⟨89, true, (248559/500000)⟩, ⟨78, true, (99817/250000)⟩, ⟨18, true, (389331/1000000)⟩, ⟨58, true, (231381/500000)⟩, ⟨15, true, (361621/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [95, 44, 21], ⟨258, true, (393003/1000000)⟩⟩, ⟨.polynomial 79, [29, 45, 34], ⟨278, true, (184657/500000)⟩⟩, ⟨.polynomial 80, [46, 20, 34], ⟨289, true, (470537/1000000)⟩⟩, ⟨.polynomial 81, [30, 86, 81], ⟨489, true, (351629/1000000)⟩⟩, ⟨.polynomial 82, [86, 57, 14], ⟨156, true, (353157/1000000)⟩⟩, ⟨.polynomial 2, [112, 52, 111, 14, 70], ⟨29, true, (117807/1000000)⟩⟩, ⟨.polynomial 84, [104, 15, 7, 55, 67], ⟨234, true, (157057/1000000)⟩⟩, ⟨.polynomial 85, [103, 18, 16, 35, 20], ⟨269, true, (161359/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (161359/1000000)⟩, ⟨234, true, (157057/1000000)⟩, ⟨29, true, (117807/1000000)⟩, ⟨156, true, (353157/1000000)⟩, ⟨489, true, (351629/1000000)⟩, ⟨289, true, (470537/1000000)⟩, ⟨278, true, (184657/500000)⟩, ⟨258, true, (393003/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 6, [10, 100, 106, 101, 76], ⟨138, true, (38831/250000)⟩⟩, ⟨.polynomial 94, [103, 0, 101, 100, 63], ⟨358, true, (3807/40000)⟩⟩, ⟨.polynomial 8, [3, 6, 19, 102, 70], ⟨248, true, (165239/1000000)⟩⟩, ⟨.polynomial 11, [45, 100, 18, 104, 70], ⟨14, true, (15633/50000)⟩⟩, ⟨.polynomial 95, [110, 8, 9, 104, 76], ⟨389, true, (158161/1000000)⟩⟩, ⟨.polynomial 14, [7, 97, 113, 22, 86], ⟨129, true, (119809/1000000)⟩⟩, ⟨.polynomial 96, [114, 10, 17, 98, 87], ⟨189, true, (205697/1000000)⟩⟩, ⟨.polynomial 15, [24, 93, 12, 98, 72], ⟨279, true, (3004/15625)⟩⟩]
def state45 : List Endpoint := [⟨279, true, (3004/15625)⟩, ⟨189, true, (205697/1000000)⟩, ⟨129, true, (119809/1000000)⟩, ⟨389, true, (158161/1000000)⟩, ⟨14, true, (15633/50000)⟩, ⟨248, true, (165239/1000000)⟩, ⟨358, true, (3807/40000)⟩, ⟨138, true, (38831/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 88, [107, 115, 11, 119, 106, 22, 86], ⟨356, true, (41607/250000)⟩⟩, ⟨.polynomial 89, [107, 16, 36, 17, 8, 112, 84], ⟨168, true, (126013/1000000)⟩⟩, ⟨.polynomial 25, [109, 123, 25, 44, 52, 113, 95], ⟨126, true, (18459/125000)⟩⟩, ⟨.polynomial 98, [111, 11, 15, 45, 6, 115, 79], ⟨268, true, (25357/250000)⟩⟩, ⟨.polynomial 31, [57, 110, 115, 113, 116, 111, 86], ⟨456, true, (196523/1000000)⟩⟩, ⟨.polynomial 32, [105, 47, 7, 63, 30, 111, 86], ⟨369, true, (7163/50000)⟩⟩, ⟨.polynomial 33, [11, 0, 18, 48, 31, 41, 83], ⟨346, true, (32123/200000)⟩⟩, ⟨.polynomial 91, [124, 19, 27, 109, 29, 106, 96], ⟨578, true, (135457/1000000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (135457/1000000)⟩, ⟨346, true, (32123/200000)⟩, ⟨369, true, (7163/50000)⟩, ⟨456, true, (196523/1000000)⟩, ⟨268, true, (25357/250000)⟩, ⟨126, true, (18459/125000)⟩, ⟨168, true, (126013/1000000)⟩, ⟨356, true, (41607/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨578, true, (135457/1000000)⟩, ⟨346, true, (32123/200000)⟩, ⟨369, true, (7163/50000)⟩, ⟨456, true, (196523/1000000)⟩, ⟨268, true, (25357/250000)⟩, ⟨126, true, (18459/125000)⟩, ⟨168, true, (126013/1000000)⟩, ⟨356, true, (41607/250000)⟩, ⟨279, true, (3004/15625)⟩, ⟨189, true, (205697/1000000)⟩, ⟨129, true, (119809/1000000)⟩, ⟨389, true, (158161/1000000)⟩, ⟨14, true, (15633/50000)⟩, ⟨248, true, (165239/1000000)⟩, ⟨358, true, (3807/40000)⟩, ⟨138, true, (38831/250000)⟩, ⟨269, true, (161359/1000000)⟩, ⟨29, true, (117807/1000000)⟩, ⟨156, true, (353157/1000000)⟩, ⟨489, true, (351629/1000000)⟩, ⟨278, true, (184657/500000)⟩, ⟨89, true, (248559/500000)⟩, ⟨78, true, (99817/250000)⟩, ⟨18, true, (389331/1000000)⟩, ⟨15, true, (361621/1000000)⟩, ⟨48, true, (352341/1000000)⟩, ⟨249, true, (72003/100000)⟩, ⟨247, false, (566999/1000000)⟩, ⟨17, true, (175621/1000000)⟩, ⟨27, true, (4543/31250)⟩, ⟨37, true, (191209/500000)⟩, ⟨378, true, (2981/25000)⟩, ⟨568, true, (39917/200000)⟩, ⟨469, true, (73971/200000)⟩, ⟨69, true, (194903/1000000)⟩, ⟨16, true, (8573/50000)⟩, ⟨236, true, (16099/125000)⟩, ⟨478, true, (165629/1000000)⟩, ⟨347, true, (205097/1000000)⟩, ⟨689, true, (41843/200000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 27, 28, 29, 31, 32, 33, 37, 38, 39, 40, 41, 45, 46, 47, 49, 50, 51, 53, 56, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 99, [92, 18, 12, 81, 91, 3, 52], ⟨56, true, (171303/1000000)⟩⟩, ⟨.polynomial 36, [93, 67, 27, 88, 18, 75, 60], ⟨257, true, (124651/1000000)⟩⟩, ⟨.polynomial 39, [85, 66, 72, 22, 12, 39, 52], ⟨178, true, (193771/1000000)⟩⟩, ⟨.polynomial 40, [15, 67, 26, 72, 28, 68, 48], ⟨79, true, (40259/250000)⟩⟩, ⟨.polynomial 41, [83, 68, 19, 73, 82, 69, 49], ⟨379, true, (3479/31250)⟩⟩, ⟨.polynomial 92, [94, 93, 6], ⟨34, true, (69323/200000)⟩⟩, ⟨.polynomial 100, [95, 40, 8], ⟨39, true, (431163/1000000)⟩⟩, ⟨.polynomial 45, [94, 3, 73], ⟨59, true, (86759/250000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (86759/250000)⟩, ⟨39, true, (431163/1000000)⟩, ⟨34, true, (69323/200000)⟩, ⟨379, true, (3479/31250)⟩, ⟨79, true, (40259/250000)⟩, ⟨178, true, (193771/1000000)⟩, ⟨257, true, (124651/1000000)⟩, ⟨56, true, (171303/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [43, 93, 14], ⟨18, true, (390473/1000000)⟩⟩, ⟨.polynomial 48, [45, 25, 11], ⟨239, true, (433411/1000000)⟩⟩, ⟨.polynomial 49, [92, 91, 13], ⟨245, true, (382523/1000000)⟩⟩, ⟨.polynomial 52, [92, 15, 43], ⟨258, true, (394013/1000000)⟩⟩, ⟨.polynomial 54, [17, 16, 18], ⟨128, true, (375113/1000000)⟩⟩, ⟨.polynomial 55, [17, 29, 52], ⟨289, true, (236001/500000)⟩⟩, ⟨.polynomial 56, [52, 9, 83], ⟨349, true, (16377/40000)⟩⟩, ⟨.polynomial 58, [83, 15, 12], ⟨158, true, (105557/250000)⟩⟩]
def state48 : List Endpoint := [⟨158, true, (105557/250000)⟩, ⟨349, true, (16377/40000)⟩, ⟨289, true, (236001/500000)⟩, ⟨128, true, (375113/1000000)⟩, ⟨258, true, (394013/1000000)⟩, ⟨245, true, (382523/1000000)⟩, ⟨239, true, (433411/1000000)⟩, ⟨18, true, (390473/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [40], ⟨13, true, (361621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 93, 52, 106, 39, 48, 14], ⟨678, true, (169201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [80, 94, 53, 107, 39, 29, 27], ⟨689, true, (106311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 21, 53, 108, 44, 97, 38], ⟨468, true, (2609/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [80, 0, 105, 108, 106, 90, 29], ⟨169, true, (35841/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [79, 89, 49, 108, 15, 101, 100], ⟨347, true, (205257/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 88, 18, 109, 114, 11, 48], ⟨247, true, (73281/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 89, 19, 110, 113, 104, 39], ⟨267, true, (12829/125000)⟩⟩]
def state49 : List Endpoint := [⟨267, true, (12829/125000)⟩, ⟨247, true, (73281/200000)⟩, ⟨347, true, (205257/1000000)⟩, ⟨169, true, (35841/250000)⟩, ⟨468, true, (2609/15625)⟩, ⟨689, true, (106311/500000)⟩, ⟨678, true, (169201/1000000)⟩, ⟨13, true, (361621/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [81, 90, 20, 111, 112, 27, 57], ⟨467, true, (157271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [82, 91, 21, 112, 50, 98, 44], ⟨478, true, (165987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 7, 60, 111, 119, 110, 16], ⟨236, true, (129119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [81, 34, 108, 0, 118, 10, 51], ⟨16, true, (86119/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [82, 35, 109, 1, 57, 58, 115], ⟨67, true, (140321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [83, 36, 110, 2, 46, 22, 21], ⟨69, true, (24477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 106, 35, 3, 56, 15, 100], ⟨469, true, (46291/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [84, 107, 36, 4, 19, 45, 15], ⟨568, true, (50317/250000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (50317/250000)⟩, ⟨469, true, (46291/125000)⟩, ⟨69, true, (24477/125000)⟩, ⟨67, true, (140321/1000000)⟩, ⟨16, true, (86119/500000)⟩, ⟨236, true, (129119/1000000)⟩, ⟨478, true, (165987/1000000)⟩, ⟨467, true, (157271/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨568, true, (50317/250000)⟩, ⟨469, true, (46291/125000)⟩, ⟨69, true, (24477/125000)⟩, ⟨67, true, (140321/1000000)⟩, ⟨16, true, (86119/500000)⟩, ⟨236, true, (129119/1000000)⟩, ⟨478, true, (165987/1000000)⟩, ⟨467, true, (157271/1000000)⟩, ⟨267, true, (12829/125000)⟩, ⟨247, true, (73281/200000)⟩, ⟨347, true, (205257/1000000)⟩, ⟨169, true, (35841/250000)⟩, ⟨468, true, (2609/15625)⟩, ⟨689, true, (106311/500000)⟩, ⟨678, true, (169201/1000000)⟩, ⟨13, true, (361621/1000000)⟩, ⟨289, true, (236001/500000)⟩, ⟨128, true, (375113/1000000)⟩, ⟨245, true, (382523/1000000)⟩, ⟨18, true, (390473/1000000)⟩, ⟨379, true, (3479/31250)⟩, ⟨257, true, (124651/1000000)⟩, ⟨56, true, (171303/1000000)⟩, ⟨578, true, (135457/1000000)⟩, ⟨346, true, (32123/200000)⟩, ⟨369, true, (7163/50000)⟩, ⟨268, true, (25357/250000)⟩, ⟨126, true, (18459/125000)⟩, ⟨168, true, (126013/1000000)⟩, ⟨279, true, (3004/15625)⟩, ⟨129, true, (119809/1000000)⟩, ⟨389, true, (158161/1000000)⟩, ⟨14, true, (15633/50000)⟩, ⟨248, true, (165239/1000000)⟩, ⟨29, true, (117807/1000000)⟩, ⟨156, true, (353157/1000000)⟩, ⟨249, true, (72003/100000)⟩, ⟨247, false, (566999/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 23, 27, 30, 31, 32, 33, 34, 36, 37, 38, 40, 42, 43, 44, 45, 49, 50, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 74, 27, 5, 29, 20, 63], ⟨679, true, (111087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 8, 9, 81, 37, 30], ⟨269, true, (80933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 3, 0, 82, 84, 78, 33], ⟨368, true, (99913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 70, 32, 12, 85, 79, 34], ⟨378, true, (120239/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [46, 66, 71, 10, 94, 44, 38], ⟨27, true, (5823/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [47, 67, 72, 11, 37, 24, 89], ⟨17, true, (44127/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [48, 68, 73, 12, 39, 54], ⟨247, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [49, 69, 74, 13, 88, 24, 37], ⟨127, true, (223223/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (223223/1000000)⟩, ⟨247, false, (566733/1000000)⟩, ⟨17, true, (44127/250000)⟩, ⟨27, true, (5823/40000)⟩, ⟨378, true, (120239/1000000)⟩, ⟨368, true, (99913/1000000)⟩, ⟨269, true, (80933/500000)⟩, ⟨679, true, (111087/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [50, 70, 75, 14, 44, 24], ⟨279, true, (48123/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 71, 73, 32, 44, 37, 20], ⟨167, true, (80093/500000)⟩⟩, ⟨.polynomial 68, [18, 9], ⟨249, true, (720569/1000000)⟩⟩, ⟨.polynomial 70, [97, 94, 23], ⟨48, true, (22061/62500)⟩⟩, ⟨.polynomial 71, [97, 6, 78], ⟨15, true, (90627/250000)⟩⟩, ⟨.polynomial 72, [35, 96, 13], ⟨58, true, (465571/1000000)⟩⟩, ⟨.polynomial 73, [18, 97, 42], ⟨18, true, (391251/1000000)⟩⟩, ⟨.polynomial 74, [18, 98, 29], ⟨78, true, (201261/500000)⟩⟩]
def state52 : List Endpoint := [⟨78, true, (201261/500000)⟩, ⟨18, true, (391251/1000000)⟩, ⟨58, true, (465571/1000000)⟩, ⟨15, true, (90627/250000)⟩, ⟨48, true, (22061/62500)⟩, ⟨249, true, (720569/1000000)⟩, ⟨167, true, (80093/500000)⟩, ⟨279, true, (48123/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 93, [99, 18, 29], ⟨89, true, (250719/500000)⟩⟩, ⟨.polynomial 75, [22, 44, 91], ⟨123, true, (369791/1000000)⟩⟩, ⟨.polynomial 76, [23, 16, 43], ⟨239, true, (86849/200000)⟩⟩, ⟨.polynomial 77, [40, 11, 85], ⟨125, true, (220437/500000)⟩⟩, ⟨.polynomial 78, [99, 46, 20], ⟨258, true, (24731/62500)⟩⟩, ⟨.polynomial 79, [29, 47, 35], ⟨278, true, (373261/1000000)⟩⟩, ⟨.polynomial 80, [48, 20, 35], ⟨289, true, (118979/250000)⟩⟩, ⟨.polynomial 81, [29, 90, 85], ⟨489, true, (351987/1000000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (351987/1000000)⟩, ⟨289, true, (118979/250000)⟩, ⟨278, true, (373261/1000000)⟩, ⟨258, true, (24731/62500)⟩, ⟨125, true, (220437/500000)⟩, ⟨239, true, (86849/200000)⟩, ⟨123, true, (369791/1000000)⟩, ⟨89, true, (250719/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 82, [90, 62, 14], ⟨156, true, (88611/250000)⟩⟩, ⟨.polynomial 2, [115, 55, 114, 14, 75], ⟨29, true, (117939/1000000)⟩⟩, ⟨.polynomial 84, [108, 15, 7, 59, 72], ⟨234, true, (1979/12500)⟩⟩, ⟨.polynomial 85, [107, 18, 16, 35, 20], ⟨269, true, (81039/500000)⟩⟩, ⟨.polynomial 6, [10, 104, 110, 105, 81], ⟨138, true, (155577/1000000)⟩⟩, ⟨.polynomial 94, [107, 0, 105, 104, 68], ⟨358, true, (47609/500000)⟩⟩, ⟨.polynomial 8, [3, 6, 19, 106, 75], ⟨248, true, (5187/31250)⟩⟩, ⟨.polynomial 11, [46, 104, 18, 108, 75], ⟨14, true, (156931/500000)⟩⟩]
def state54 : List Endpoint := [⟨14, true, (156931/500000)⟩, ⟨248, true, (5187/31250)⟩, ⟨358, true, (47609/500000)⟩, ⟨138, true, (155577/1000000)⟩, ⟨269, true, (81039/500000)⟩, ⟨234, true, (1979/12500)⟩, ⟨29, true, (117939/1000000)⟩, ⟨156, true, (88611/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨14, true, (156931/500000)⟩, ⟨248, true, (5187/31250)⟩, ⟨358, true, (47609/500000)⟩, ⟨138, true, (155577/1000000)⟩, ⟨269, true, (81039/500000)⟩, ⟨29, true, (117939/1000000)⟩, ⟨156, true, (88611/250000)⟩, ⟨489, true, (351987/1000000)⟩, ⟨289, true, (118979/250000)⟩, ⟨278, true, (373261/1000000)⟩, ⟨258, true, (24731/62500)⟩, ⟨125, true, (220437/500000)⟩, ⟨89, true, (250719/500000)⟩, ⟨78, true, (201261/500000)⟩, ⟨18, true, (391251/1000000)⟩, ⟨58, true, (465571/1000000)⟩, ⟨15, true, (90627/250000)⟩, ⟨48, true, (22061/62500)⟩, ⟨249, true, (720569/1000000)⟩, ⟨247, false, (566733/1000000)⟩, ⟨17, true, (44127/250000)⟩, ⟨27, true, (5823/40000)⟩, ⟨378, true, (120239/1000000)⟩, ⟨368, true, (99913/1000000)⟩, ⟨568, true, (50317/250000)⟩, ⟨469, true, (46291/125000)⟩, ⟨69, true, (24477/125000)⟩, ⟨16, true, (86119/500000)⟩, ⟨236, true, (129119/1000000)⟩, ⟨478, true, (165987/1000000)⟩, ⟨267, true, (12829/125000)⟩, ⟨347, true, (205257/1000000)⟩, ⟨689, true, (106311/500000)⟩, ⟨678, true, (169201/1000000)⟩, ⟨13, true, (361621/1000000)⟩, ⟨245, true, (382523/1000000)⟩, ⟨346, true, (32123/200000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨48, false, (276882887/502000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 32, 33, 34, 36, 37, 38, 40, 42, 45, 46, 47, 50, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [81, 7, 8, 75, 48], ⟨389, true, (31853/200000)⟩⟩, ⟨.polynomial 14, [6, 68, 84, 19, 57], ⟨129, true, (119913/1000000)⟩⟩, ⟨.polynomial 96, [85, 9, 14, 69, 58], ⟨189, true, (207183/1000000)⟩⟩, ⟨.polynomial 15, [21, 64, 11, 69, 44], ⟨279, true, (193211/1000000)⟩⟩, ⟨.polynomial 89, [77, 14, 27, 15, 7, 82, 55], ⟨168, true, (25317/200000)⟩⟩, ⟨.polynomial 25, [79, 92, 21, 33, 39, 83, 65], ⟨126, true, (9261/62500)⟩⟩, ⟨.polynomial 98, [81, 10, 13, 34, 5, 85, 50], ⟨268, true, (163/1600)⟩⟩, ⟨.polynomial 31, [42, 80, 85, 83, 86, 81, 57], ⟨456, true, (7861/40000)⟩⟩]
def state55 : List Endpoint := [⟨456, true, (7861/40000)⟩, ⟨268, true, (163/1600)⟩, ⟨126, true, (9261/62500)⟩, ⟨168, true, (25317/200000)⟩, ⟨279, true, (193211/1000000)⟩, ⟨189, true, (207183/1000000)⟩, ⟨129, true, (119913/1000000)⟩, ⟨389, true, (31853/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 101, [43, 81, 80, 36, 19, 44, 57], ⟨356, true, (83611/500000)⟩⟩, ⟨.polynomial 32, [76, 37, 7, 45, 27, 82, 58], ⟨369, true, (28721/200000)⟩⟩, ⟨.polynomial 33, [11, 0, 17, 38, 28, 33, 55], ⟨346, true, (32237/200000)⟩⟩, ⟨.polynomial 91, [95, 18, 24, 80, 26, 77, 67], ⟨578, true, (68087/500000)⟩⟩, ⟨.polynomial 99, [101, 18, 12, 90, 100, 4, 61], ⟨56, true, (10741/62500)⟩⟩, ⟨.polynomial 36, [102, 76, 31, 97, 18, 84, 69], ⟨257, true, (62363/500000)⟩⟩, ⟨.polynomial 39, [94, 75, 81, 23, 12, 43, 61], ⟨178, true, (24387/125000)⟩⟩, ⟨.polynomial 40, [15, 76, 29, 81, 32, 77, 57], ⟨79, true, (16161/100000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (16161/100000)⟩, ⟨178, true, (24387/125000)⟩, ⟨257, true, (62363/500000)⟩, ⟨56, true, (10741/62500)⟩, ⟨578, true, (68087/500000)⟩, ⟨346, true, (32237/200000)⟩, ⟨369, true, (28721/200000)⟩, ⟨356, true, (83611/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [92, 77, 19, 82, 91, 78, 58], ⟨379, true, (55683/500000)⟩⟩, ⟨.polynomial 92, [103, 102, 6], ⟨34, true, (69437/200000)⟩⟩, ⟨.polynomial 100, [104, 44, 8], ⟨39, true, (432421/1000000)⟩⟩, ⟨.polynomial 45, [103, 3, 82], ⟨59, true, (34761/100000)⟩⟩, ⟨.polynomial 46, [47, 102, 15], ⟨18, true, (391823/1000000)⟩⟩, ⟨.polynomial 48, [49, 25, 11], ⟨239, true, (217401/500000)⟩⟩, ⟨.polynomial 49, [101, 100, 14], ⟨245, true, (15301/40000)⟩⟩, ⟨.polynomial 52, [101, 16, 47], ⟨258, true, (396143/1000000)⟩⟩]
def state57 : List Endpoint := [⟨258, true, (396143/1000000)⟩, ⟨245, true, (15301/40000)⟩, ⟨239, true, (217401/500000)⟩, ⟨18, true, (391823/1000000)⟩, ⟨59, true, (34761/100000)⟩, ⟨39, true, (432421/1000000)⟩, ⟨34, true, (69437/200000)⟩, ⟨379, true, (55683/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 54, [18, 17, 19], ⟨128, true, (94159/250000)⟩⟩, ⟨.polynomial 102, [55, 18, 58], ⟨278, true, (93427/250000)⟩⟩, ⟨.polynomial 55, [19, 30, 58], ⟨289, true, (19063/40000)⟩⟩, ⟨.polynomial 56, [58, 10, 93], ⟨349, true, (409623/1000000)⟩⟩, ⟨.polynomial 58, [93, 16, 13], ⟨158, true, (42427/100000)⟩⟩, ⟨.polynomial 64, [45], ⟨13, true, (90627/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 103, 57, 116, 42, 29, 27], ⟨689, true, (214233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [89, 21, 57, 117, 48, 106, 38], ⟨468, true, (33447/200000)⟩⟩]
def state58 : List Endpoint := [⟨468, true, (33447/200000)⟩, ⟨689, true, (214233/1000000)⟩, ⟨13, true, (90627/250000)⟩, ⟨158, true, (42427/100000)⟩, ⟨349, true, (409623/1000000)⟩, ⟨289, true, (19063/40000)⟩, ⟨278, true, (93427/250000)⟩, ⟨128, true, (94159/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [89, 0, 114, 117, 115, 99, 29], ⟨169, true, (71807/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [88, 98, 53, 117, 15, 110, 109], ⟨347, true, (205337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [88, 97, 18, 118, 123, 11, 52], ⟨247, true, (366571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [89, 98, 19, 119, 122, 113, 39], ⟨267, true, (102733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [90, 99, 20, 120, 121, 28, 61], ⟨467, true, (39357/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [91, 100, 21, 121, 54, 107, 44], ⟨478, true, (166127/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 7, 64, 120, 128, 119, 16], ⟨236, true, (64633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [90, 30, 117, 0, 127, 9, 55], ⟨16, true, (172553/1000000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (172553/1000000)⟩, ⟨236, true, (64633/500000)⟩, ⟨478, true, (166127/1000000)⟩, ⟨467, true, (39357/250000)⟩, ⟨267, true, (102733/1000000)⟩, ⟨247, true, (366571/1000000)⟩, ⟨347, true, (205337/1000000)⟩, ⟨169, true, (71807/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨16, true, (172553/1000000)⟩, ⟨236, true, (64633/500000)⟩, ⟨478, true, (166127/1000000)⟩, ⟨467, true, (39357/250000)⟩, ⟨267, true, (102733/1000000)⟩, ⟨247, true, (366571/1000000)⟩, ⟨347, true, (205337/1000000)⟩, ⟨169, true, (71807/500000)⟩, ⟨468, true, (33447/200000)⟩, ⟨689, true, (214233/1000000)⟩, ⟨13, true, (90627/250000)⟩, ⟨158, true, (42427/100000)⟩, ⟨349, true, (409623/1000000)⟩, ⟨289, true, (19063/40000)⟩, ⟨278, true, (93427/250000)⟩, ⟨128, true, (94159/250000)⟩, ⟨258, true, (396143/1000000)⟩, ⟨245, true, (15301/40000)⟩, ⟨18, true, (391823/1000000)⟩, ⟨59, true, (34761/100000)⟩, ⟨39, true, (432421/1000000)⟩, ⟨379, true, (55683/500000)⟩, ⟨178, true, (24387/125000)⟩, ⟨257, true, (62363/500000)⟩, ⟨56, true, (10741/62500)⟩, ⟨578, true, (68087/500000)⟩, ⟨346, true, (32237/200000)⟩, ⟨369, true, (28721/200000)⟩, ⟨356, true, (83611/500000)⟩, ⟨456, true, (7861/40000)⟩, ⟨268, true, (163/1600)⟩, ⟨126, true, (9261/62500)⟩, ⟨168, true, (25317/200000)⟩, ⟨279, true, (193211/1000000)⟩, ⟨129, true, (119913/1000000)⟩, ⟨389, true, (31853/200000)⟩, ⟨14, true, (156931/500000)⟩, ⟨248, true, (5187/31250)⟩, ⟨358, true, (47609/500000)⟩, ⟨29, true, (117939/1000000)⟩, ⟨156, true, (88611/250000)⟩, ⟨78, true, (201261/500000)⟩, ⟨249, true, (720569/1000000)⟩, ⟨247, false, (566733/1000000)⟩, ⟨27, true, (5823/40000)⟩, ⟨378, true, (120239/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (64287/500000)⟩, ⟨589, false, (5409680089/7875125000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 45, 46, 53, 58, 59, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [60, 28, 86, 1, 39, 20, 19], ⟨69, true, (196207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 82, 32, 2, 43, 13, 76], ⟨469, true, (92637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [61, 83, 33, 3, 18, 40, 13], ⟨568, true, (20207/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 84, 34, 4, 17, 48, 25], ⟨678, true, (170617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 85, 35, 5, 37, 25, 74], ⟨679, true, (27811/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [48, 8, 9, 92, 47, 38], ⟨269, true, (40581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [62, 4, 0, 93, 95, 89, 41], ⟨368, true, (100031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 81, 40, 12, 96, 90, 42], ⟨378, true, (120713/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (120713/1000000)⟩, ⟨368, true, (100031/1000000)⟩, ⟨269, true, (40581/250000)⟩, ⟨679, true, (27811/250000)⟩, ⟨678, true, (170617/1000000)⟩, ⟨568, true, (20207/100000)⟩, ⟨469, true, (92637/250000)⟩, ⟨69, true, (196207/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [63, 5, 38, 94, 52, 100, 49], ⟨67, true, (35173/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [59, 78, 83, 11, 106, 57, 48], ⟨27, true, (2276/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [60, 79, 84, 12, 46, 28, 101], ⟨17, true, (4423/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [61, 80, 85, 13, 48, 67], ⟨247, false, (566613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [62, 81, 86, 14, 100, 27, 46], ⟨127, true, (223539/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [63, 82, 87, 15, 55, 26], ⟨279, true, (96659/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 83, 85, 39, 54, 46, 21], ⟨167, true, (160809/1000000)⟩⟩, ⟨.polynomial 68, [19, 10], ⟨249, true, (720827/1000000)⟩⟩]
def state61 : List Endpoint := [⟨249, true, (720827/1000000)⟩, ⟨167, true, (160809/1000000)⟩, ⟨279, true, (96659/500000)⟩, ⟨127, true, (223539/1000000)⟩, ⟨247, false, (566613/1000000)⟩, ⟨17, true, (4423/25000)⟩, ⟨27, true, (2276/15625)⟩, ⟨67, true, (35173/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 70, [109, 106, 24], ⟨48, true, (70647/200000)⟩⟩, ⟨.polynomial 71, [109, 6, 90], ⟨15, true, (9073/25000)⟩⟩, ⟨.polynomial 72, [42, 108, 15], ⟨58, true, (233463/500000)⟩⟩, ⟨.polynomial 73, [19, 109, 51], ⟨18, true, (196069/500000)⟩⟩, ⟨.polynomial 74, [11, 110, 16], ⟨78, true, (404309/1000000)⟩⟩, ⟨.polynomial 93, [111, 20, 30], ⟨89, true, (6293/12500)⟩⟩, ⟨.polynomial 75, [23, 53, 103], ⟨123, true, (185221/500000)⟩⟩, ⟨.polynomial 76, [24, 17, 50], ⟨239, true, (87039/200000)⟩⟩]
def state62 : List Endpoint := [⟨239, true, (87039/200000)⟩, ⟨123, true, (185221/500000)⟩, ⟨89, true, (6293/12500)⟩, ⟨78, true, (404309/1000000)⟩, ⟨18, true, (196069/500000)⟩, ⟨58, true, (233463/500000)⟩, ⟨15, true, (9073/25000)⟩, ⟨48, true, (70647/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨239, true, (87039/200000)⟩, ⟨123, true, (185221/500000)⟩, ⟨89, true, (6293/12500)⟩, ⟨78, true, (404309/1000000)⟩, ⟨18, true, (196069/500000)⟩, ⟨58, true, (233463/500000)⟩, ⟨15, true, (9073/25000)⟩, ⟨48, true, (70647/200000)⟩, ⟨249, true, (720827/1000000)⟩, ⟨167, true, (160809/1000000)⟩, ⟨279, true, (96659/500000)⟩, ⟨127, true, (223539/1000000)⟩, ⟨247, false, (566613/1000000)⟩, ⟨17, true, (4423/25000)⟩, ⟨27, true, (2276/15625)⟩, ⟨378, true, (120713/1000000)⟩, ⟨368, true, (100031/1000000)⟩, ⟨269, true, (40581/250000)⟩, ⟨678, true, (170617/1000000)⟩, ⟨568, true, (20207/100000)⟩, ⟨469, true, (92637/250000)⟩, ⟨69, true, (196207/1000000)⟩, ⟨16, true, (172553/1000000)⟩, ⟨236, true, (64633/500000)⟩, ⟨478, true, (166127/1000000)⟩, ⟨267, true, (102733/1000000)⟩, ⟨347, true, (205337/1000000)⟩, ⟨689, true, (214233/1000000)⟩, ⟨13, true, (90627/250000)⟩, ⟨245, true, (15301/40000)⟩, ⟨257, true, (62363/500000)⟩, ⟨346, true, (32237/200000)⟩, ⟨456, true, (7861/40000)⟩, ⟨268, true, (163/1600)⟩, ⟨129, true, (119913/1000000)⟩, ⟨248, true, (5187/31250)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 30, 33, 34, 41, 47, 50, 53, 54, 58, 61, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 77, [30, 11, 61], ⟨125, true, (88253/200000)⟩⟩, ⟨.polynomial 78, [75, 34, 20], ⟨258, true, (79389/200000)⟩⟩, ⟨.polynomial 79, [27, 35, 20], ⟨278, true, (15009/40000)⟩⟩, ⟨.polynomial 80, [36, 20, 30], ⟨289, true, (14951/31250)⟩⟩, ⟨.polynomial 81, [28, 66, 61], ⟨489, true, (352127/1000000)⟩⟩, ⟨.polynomial 82, [66, 41, 14], ⟨156, true, (355067/1000000)⟩⟩, ⟨.polynomial 2, [91, 40, 90, 14, 52], ⟨29, true, (59001/500000)⟩⟩, ⟨.polynomial 84, [84, 15, 7, 42, 49], ⟨234, true, (158897/1000000)⟩⟩]
def state63 : List Endpoint := [⟨234, true, (158897/1000000)⟩, ⟨29, true, (59001/500000)⟩, ⟨156, true, (355067/1000000)⟩, ⟨489, true, (352127/1000000)⟩, ⟨289, true, (14951/31250)⟩, ⟨278, true, (15009/40000)⟩, ⟨258, true, (79389/200000)⟩, ⟨125, true, (88253/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 85, [83, 18, 16, 33, 20], ⟨269, true, (162423/1000000)⟩⟩, ⟨.polynomial 6, [10, 80, 86, 81, 58], ⟨138, true, (9731/62500)⟩⟩, ⟨.polynomial 94, [83, 0, 81, 80, 47], ⟨358, true, (95239/1000000)⟩⟩, ⟨.polynomial 8, [3, 6, 19, 82, 52], ⟨248, true, (166321/1000000)⟩⟩, ⟨.polynomial 11, [40, 80, 18, 84, 52], ⟨14, true, (31437/100000)⟩⟩, ⟨.polynomial 95, [90, 8, 9, 84, 58], ⟨389, true, (4993/31250)⟩⟩, ⟨.polynomial 14, [7, 77, 93, 22, 67], ⟨129, true, (119963/1000000)⟩⟩, ⟨.polynomial 96, [94, 10, 17, 78, 68], ⟨189, true, (207869/1000000)⟩⟩]
def state64 : List Endpoint := [⟨189, true, (207869/1000000)⟩, ⟨129, true, (119963/1000000)⟩, ⟨389, true, (4993/31250)⟩, ⟨14, true, (31437/100000)⟩, ⟨248, true, (166321/1000000)⟩, ⟨358, true, (95239/1000000)⟩, ⟨138, true, (9731/62500)⟩, ⟨269, true, (162423/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 15, [24, 73, 12, 78, 54], ⟨279, true, (193659/1000000)⟩⟩, ⟨.polynomial 89, [86, 15, 33, 16, 7, 91, 65], ⟨168, true, (203/1600)⟩⟩, ⟨.polynomial 25, [88, 101, 24, 41, 46, 92, 74], ⟨126, true, (148391/1000000)⟩⟩, ⟨.polynomial 98, [90, 10, 14, 42, 5, 94, 60], ⟨268, true, (102077/1000000)⟩⟩, ⟨.polynomial 101, [49, 89, 88, 43, 19, 51, 66], ⟨356, true, (4191/25000)⟩⟩, ⟨.polynomial 32, [84, 44, 6, 52, 29, 90, 67], ⟨369, true, (143771/1000000)⟩⟩, ⟨.polynomial 33, [10, 0, 17, 45, 30, 38, 64], ⟨346, true, (80739/500000)⟩⟩, ⟨.polynomial 91, [103, 18, 26, 88, 28, 85, 76], ⟨578, true, (6827/50000)⟩⟩]
def state65 : List Endpoint := [⟨578, true, (6827/50000)⟩, ⟨346, true, (80739/500000)⟩, ⟨369, true, (143771/1000000)⟩, ⟨356, true, (4191/25000)⟩, ⟨268, true, (102077/1000000)⟩, ⟨126, true, (148391/1000000)⟩, ⟨168, true, (203/1600)⟩, ⟨279, true, (193659/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 99, [109, 18, 11, 98, 108, 56, 70], ⟨56, true, (43029/250000)⟩⟩, ⟨.polynomial 36, [110, 84, 33, 105, 18, 92, 78], ⟨257, true, (62381/500000)⟩⟩, ⟨.polynomial 39, [102, 83, 89, 23, 11, 50, 70], ⟨178, true, (195749/1000000)⟩⟩, ⟨.polynomial 40, [14, 84, 31, 89, 34, 85, 66], ⟨79, true, (161863/1000000)⟩⟩, ⟨.polynomial 41, [100, 85, 18, 90, 99, 86, 67], ⟨379, true, (22277/200000)⟩⟩, ⟨.polynomial 92, [111, 110, 6], ⟨34, true, (173739/500000)⟩⟩, ⟨.polynomial 100, [112, 51, 8], ⟨39, true, (216489/500000)⟩⟩, ⟨.polynomial 45, [111, 3, 90], ⟨59, true, (347863/1000000)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (347863/1000000)⟩, ⟨39, true, (216489/500000)⟩, ⟨34, true, (173739/500000)⟩, ⟨379, true, (22277/200000)⟩, ⟨79, true, (161863/1000000)⟩, ⟨178, true, (195749/1000000)⟩, ⟨257, true, (62381/500000)⟩, ⟨56, true, (43029/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 46, [54, 110, 14], ⟨18, true, (98107/250000)⟩⟩, ⟨.polynomial 48, [56, 24, 11], ⟨239, true, (21773/50000)⟩⟩, ⟨.polynomial 52, [108, 14, 53], ⟨258, true, (397147/1000000)⟩⟩, ⟨.polynomial 54, [16, 15, 17], ⟨128, true, (377343/1000000)⟩⟩, ⟨.polynomial 102, [61, 16, 54], ⟨278, true, (375427/1000000)⟩⟩, ⟨.polynomial 55, [17, 28, 64], ⟨289, true, (478733/1000000)⟩⟩, ⟨.polynomial 56, [64, 9, 100], ⟨349, true, (204861/500000)⟩⟩, ⟨.polynomial 58, [100, 15, 12], ⟨158, true, (425289/1000000)⟩⟩]
def state67 : List Endpoint := [⟨158, true, (425289/1000000)⟩, ⟨349, true, (204861/500000)⟩, ⟨289, true, (478733/1000000)⟩, ⟨278, true, (375427/1000000)⟩, ⟨128, true, (377343/1000000)⟩, ⟨258, true, (397147/1000000)⟩, ⟨239, true, (21773/50000)⟩, ⟨18, true, (98107/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 64, [46], ⟨13, true, (9073/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [96, 110, 63, 123, 43, 27, 25], ⟨689, true, (107489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [96, 20, 63, 124, 49, 113, 37], ⟨468, true, (41837/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 104, 56, 123, 13, 116, 115], ⟨347, true, (102689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [95, 103, 16, 124, 127, 118, 35], ⟨267, true, (51391/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [96, 104, 17, 125, 126, 77, 65], ⟨467, true, (157499/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [97, 105, 18, 126, 53, 112, 41], ⟨478, true, (166183/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [97, 5, 68, 125, 133, 124, 13], ⟨236, true, (16167/125000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (16167/125000)⟩, ⟨478, true, (166183/1000000)⟩, ⟨467, true, (157499/1000000)⟩, ⟨267, true, (51391/500000)⟩, ⟨347, true, (102689/500000)⟩, ⟨468, true, (41837/250000)⟩, ⟨689, true, (107489/500000)⟩, ⟨13, true, (9073/25000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (16167/125000)⟩, ⟨478, true, (166183/1000000)⟩, ⟨467, true, (157499/1000000)⟩, ⟨267, true, (51391/500000)⟩, ⟨347, true, (102689/500000)⟩, ⟨468, true, (41837/250000)⟩, ⟨689, true, (107489/500000)⟩, ⟨13, true, (9073/25000)⟩, ⟨158, true, (425289/1000000)⟩, ⟨349, true, (204861/500000)⟩, ⟨289, true, (478733/1000000)⟩, ⟨278, true, (375427/1000000)⟩, ⟨128, true, (377343/1000000)⟩, ⟨258, true, (397147/1000000)⟩, ⟨18, true, (98107/250000)⟩, ⟨59, true, (347863/1000000)⟩, ⟨39, true, (216489/500000)⟩, ⟨379, true, (22277/200000)⟩, ⟨178, true, (195749/1000000)⟩, ⟨257, true, (62381/500000)⟩, ⟨56, true, (43029/250000)⟩, ⟨346, true, (80739/500000)⟩, ⟨369, true, (143771/1000000)⟩, ⟨356, true, (4191/25000)⟩, ⟨268, true, (102077/1000000)⟩, ⟨126, true, (148391/1000000)⟩, ⟨168, true, (203/1600)⟩, ⟨279, true, (193659/1000000)⟩, ⟨129, true, (119963/1000000)⟩, ⟨389, true, (4993/31250)⟩, ⟨14, true, (31437/100000)⟩, ⟨248, true, (166321/1000000)⟩, ⟨358, true, (95239/1000000)⟩, ⟨29, true, (59001/500000)⟩, ⟨78, true, (404309/1000000)⟩, ⟨15, true, (9073/25000)⟩, ⟨249, true, (720827/1000000)⟩, ⟨247, false, (566613/1000000)⟩, ⟨27, true, (2276/15625)⟩, ⟨378, true, (120713/1000000)⟩, ⟨245, true, (15301/40000)⟩, ⟨456, true, (7861/40000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 41, 51, 54, 56, 60, 62, 63, 77, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [54, 23, 80, 0, 90, 7, 35], ⟨16, true, (172699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [55, 24, 81, 1, 34, 17, 16], ⟨69, true, (39277/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 77, 27, 2, 38, 11, 71], ⟨469, true, (370649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [56, 78, 28, 3, 16, 35, 11], ⟨568, true, (10123/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 79, 29, 4, 15, 43, 22], ⟨678, true, (171309/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 80, 30, 5, 32, 22, 69], ⟨679, true, (111317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [43, 8, 9, 87, 42, 33], ⟨269, true, (162541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 4, 0, 88, 90, 84, 36], ⟨368, true, (20017/200000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (20017/200000)⟩, ⟨269, true, (162541/1000000)⟩, ⟨679, true, (111317/1000000)⟩, ⟨678, true, (171309/1000000)⟩, ⟨568, true, (10123/50000)⟩, ⟨469, true, (370649/1000000)⟩, ⟨69, true, (39277/200000)⟩, ⟨16, true, (172699/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [57, 4, 32, 88, 46, 94, 42], ⟨67, true, (140939/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [53, 72, 77, 10, 39, 23, 94], ⟨17, true, (1771/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [54, 73, 78, 11, 41, 60], ⟨247, false, (566559/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 74, 79, 12, 93, 23, 39], ⟨127, true, (27961/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [56, 75, 80, 13, 48, 22], ⟨279, true, (48427/250000)⟩⟩, ⟨.polynomial 68, [16, 7], ⟨249, true, (720949/1000000)⟩⟩, ⟨.polynomial 70, [101, 98, 19], ⟨48, true, (88337/250000)⟩⟩, ⟨.polynomial 71, [101, 5, 82], ⟨15, true, (3631/10000)⟩⟩]
def state70 : List Endpoint := [⟨15, true, (3631/10000)⟩, ⟨48, true, (88337/250000)⟩, ⟨249, true, (720949/1000000)⟩, ⟨279, true, (48427/250000)⟩, ⟨127, true, (27961/125000)⟩, ⟨247, false, (566559/1000000)⟩, ⟨17, true, (1771/10000)⟩, ⟨67, true, (140939/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 72, [36, 100, 12], ⟨58, true, (58447/125000)⟩⟩, ⟨.polynomial 73, [16, 101, 43], ⟨18, true, (196287/500000)⟩⟩, ⟨.polynomial 74, [9, 102, 13], ⟨78, true, (6332/15625)⟩⟩, ⟨.polynomial 93, [103, 17, 25], ⟨89, true, (504363/1000000)⟩⟩, ⟨.polynomial 75, [20, 45, 95], ⟨123, true, (370727/1000000)⟩⟩, ⟨.polynomial 76, [21, 14, 43], ⟨239, true, (6807/15625)⟩⟩, ⟨.polynomial 77, [41, 10, 89], ⟨125, true, (8829/20000)⟩⟩, ⟨.polynomial 78, [103, 47, 19], ⟨258, true, (397537/1000000)⟩⟩]
def state71 : List Endpoint := [⟨258, true, (397537/1000000)⟩, ⟨125, true, (8829/20000)⟩, ⟨239, true, (6807/15625)⟩, ⟨123, true, (370727/1000000)⟩, ⟨89, true, (504363/1000000)⟩, ⟨78, true, (6332/15625)⟩, ⟨18, true, (196287/500000)⟩, ⟨58, true, (58447/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨258, true, (397537/1000000)⟩, ⟨125, true, (8829/20000)⟩, ⟨239, true, (6807/15625)⟩, ⟨123, true, (370727/1000000)⟩, ⟨89, true, (504363/1000000)⟩, ⟨78, true, (6332/15625)⟩, ⟨18, true, (196287/500000)⟩, ⟨58, true, (58447/125000)⟩, ⟨15, true, (3631/10000)⟩, ⟨48, true, (88337/250000)⟩, ⟨249, true, (720949/1000000)⟩, ⟨279, true, (48427/250000)⟩, ⟨247, false, (566559/1000000)⟩, ⟨17, true, (1771/10000)⟩, ⟨368, true, (20017/200000)⟩, ⟨269, true, (162541/1000000)⟩, ⟨678, true, (171309/1000000)⟩, ⟨568, true, (10123/50000)⟩, ⟨469, true, (370649/1000000)⟩, ⟨69, true, (39277/200000)⟩, ⟨16, true, (172699/1000000)⟩, ⟨236, true, (16167/125000)⟩, ⟨478, true, (166183/1000000)⟩, ⟨267, true, (51391/500000)⟩, ⟨347, true, (102689/500000)⟩, ⟨689, true, (107489/500000)⟩, ⟨13, true, (9073/25000)⟩, ⟨346, true, (80739/500000)⟩, ⟨268, true, (102077/1000000)⟩, ⟨129, true, (119963/1000000)⟩, ⟨248, true, (166321/1000000)⟩, ⟨245, true, (15301/40000)⟩, ⟨456, true, (7861/40000)⟩, ⟨567, true, (50629/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 45, 48, 52, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 79, [23, 28, 16], ⟨278, true, (47021/125000)⟩⟩, ⟨.polynomial 80, [29, 16, 26], ⟨289, true, (119899/250000)⟩⟩, ⟨.polynomial 81, [24, 60, 55], ⟨489, true, (352183/1000000)⟩⟩, ⟨.polynomial 2, [84, 32, 83, 13, 45], ⟨29, true, (118031/1000000)⟩⟩, ⟨.polynomial 84, [77, 14, 6, 34, 43], ⟨234, true, (159163/1000000)⟩⟩, ⟨.polynomial 85, [76, 16, 15, 28, 17], ⟨269, true, (162587/1000000)⟩⟩, ⟨.polynomial 6, [9, 73, 79, 74, 51], ⟨138, true, (38937/250000)⟩⟩, ⟨.polynomial 94, [76, 0, 74, 73, 41], ⟨358, true, (5953/62500)⟩⟩]
def state72 : List Endpoint := [⟨358, true, (5953/62500)⟩, ⟨138, true, (38937/250000)⟩, ⟨269, true, (162587/1000000)⟩, ⟨234, true, (159163/1000000)⟩, ⟨29, true, (118031/1000000)⟩, ⟨489, true, (352183/1000000)⟩, ⟨289, true, (119899/250000)⟩, ⟨278, true, (47021/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 8, [3, 5, 18, 75, 46], ⟨248, true, (6659/40000)⟩⟩, ⟨.polynomial 11, [35, 73, 17, 77, 46], ⟨14, true, (1573/5000)⟩⟩, ⟨.polynomial 95, [83, 7, 8, 77, 51], ⟨389, true, (16001/100000)⟩⟩, ⟨.polynomial 14, [7, 70, 86, 21, 60], ⟨129, true, (59993/500000)⟩⟩, ⟨.polynomial 96, [87, 9, 16, 71, 61], ⟨189, true, (26023/125000)⟩⟩, ⟨.polynomial 15, [23, 66, 11, 71, 48], ⟨279, true, (193867/1000000)⟩⟩, ⟨.polynomial 89, [79, 14, 28, 15, 7, 84, 58], ⟨168, true, (127011/1000000)⟩⟩, ⟨.polynomial 25, [81, 94, 23, 36, 41, 85, 67], ⟨126, true, (148491/1000000)⟩⟩]
def state73 : List Endpoint := [⟨126, true, (148491/1000000)⟩, ⟨168, true, (127011/1000000)⟩, ⟨279, true, (193867/1000000)⟩, ⟨189, true, (26023/125000)⟩, ⟨129, true, (59993/500000)⟩, ⟨389, true, (16001/100000)⟩, ⟨14, true, (1573/5000)⟩, ⟨248, true, (6659/40000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 98, [83, 10, 13, 37, 5, 87, 54], ⟨268, true, (10217/100000)⟩⟩, ⟨.polynomial 101, [48, 82, 81, 38, 18, 44, 59], ⟨356, true, (3357/20000)⟩⟩, ⟨.polynomial 32, [77, 39, 6, 45, 28, 83, 60], ⟨369, true, (143853/1000000)⟩⟩, ⟨.polynomial 33, [10, 0, 16, 40, 29, 33, 58], ⟨346, true, (80807/500000)⟩⟩, ⟨.polynomial 91, [96, 17, 25, 81, 27, 78, 69], ⟨578, true, (34181/250000)⟩⟩, ⟨.polynomial 36, [102, 76, 31, 97, 17, 84, 70], ⟨257, true, (62389/500000)⟩⟩, ⟨.polynomial 39, [94, 75, 81, 21, 10, 44, 62], ⟨178, true, (98031/500000)⟩⟩, ⟨.polynomial 40, [13, 76, 29, 81, 32, 77, 59], ⟨79, true, (80991/500000)⟩⟩]
def state74 : List Endpoint := [⟨79, true, (80991/500000)⟩, ⟨178, true, (98031/500000)⟩, ⟨257, true, (62389/500000)⟩, ⟨578, true, (34181/250000)⟩, ⟨346, true, (80807/500000)⟩, ⟨369, true, (143853/1000000)⟩, ⟨356, true, (3357/20000)⟩, ⟨268, true, (10217/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 41, [92, 77, 17, 82, 91, 78, 60], ⟨379, true, (3481/31250)⟩⟩, ⟨.polynomial 92, [103, 102, 5], ⟨34, true, (173807/500000)⟩⟩, ⟨.polynomial 100, [104, 45, 7], ⟨39, true, (216619/500000)⟩⟩, ⟨.polynomial 45, [103, 3, 82], ⟨59, true, (173991/500000)⟩⟩, ⟨.polynomial 46, [48, 102, 13], ⟨18, true, (39271/100000)⟩⟩, ⟨.polynomial 48, [50, 23, 10], ⟨239, true, (6809/15625)⟩⟩, ⟨.polynomial 52, [100, 13, 47], ⟨258, true, (39763/100000)⟩⟩, ⟨.polynomial 54, [15, 14, 16], ⟨128, true, (47209/125000)⟩⟩]
def state75 : List Endpoint := [⟨128, true, (47209/125000)⟩, ⟨258, true, (39763/100000)⟩, ⟨239, true, (6809/15625)⟩, ⟨18, true, (39271/100000)⟩, ⟨59, true, (173991/500000)⟩, ⟨39, true, (216619/500000)⟩, ⟨34, true, (173807/500000)⟩, ⟨379, true, (3481/31250)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 55, [15, 26, 57], ⟨289, true, (95947/200000)⟩⟩, ⟨.polynomial 56, [57, 8, 91], ⟨349, true, (40977/100000)⟩⟩, ⟨.polynomial 58, [91, 13, 11], ⟨158, true, (212893/500000)⟩⟩, ⟨.polynomial 64, [43], ⟨13, true, (3631/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 101, 56, 114, 40, 25, 23], ⟨689, true, (215321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [87, 18, 56, 115, 46, 104, 34], ⟨468, true, (837/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 95, 51, 114, 12, 107, 106], ⟨347, true, (205397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [86, 94, 15, 115, 118, 109, 33], ⟨267, true, (20561/200000)⟩⟩]
def state76 : List Endpoint := [⟨267, true, (20561/200000)⟩, ⟨347, true, (205397/1000000)⟩, ⟨468, true, (837/5000)⟩, ⟨689, true, (215321/1000000)⟩, ⟨13, true, (3631/10000)⟩, ⟨158, true, (212893/500000)⟩, ⟨349, true, (40977/100000)⟩, ⟨289, true, (95947/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨267, true, (20561/200000)⟩, ⟨347, true, (205397/1000000)⟩, ⟨468, true, (837/5000)⟩, ⟨689, true, (215321/1000000)⟩, ⟨13, true, (3631/10000)⟩, ⟨158, true, (212893/500000)⟩, ⟨349, true, (40977/100000)⟩, ⟨289, true, (95947/200000)⟩, ⟨128, true, (47209/125000)⟩, ⟨258, true, (39763/100000)⟩, ⟨239, true, (6809/15625)⟩, ⟨18, true, (39271/100000)⟩, ⟨59, true, (173991/500000)⟩, ⟨39, true, (216619/500000)⟩, ⟨379, true, (3481/31250)⟩, ⟨79, true, (80991/500000)⟩, ⟨257, true, (62389/500000)⟩, ⟨346, true, (80807/500000)⟩, ⟨369, true, (143853/1000000)⟩, ⟨356, true, (3357/20000)⟩, ⟨268, true, (10217/100000)⟩, ⟨126, true, (148491/1000000)⟩, ⟨168, true, (127011/1000000)⟩, ⟨279, true, (193867/1000000)⟩, ⟨129, true, (59993/500000)⟩, ⟨389, true, (16001/100000)⟩, ⟨14, true, (1573/5000)⟩, ⟨248, true, (6659/40000)⟩, ⟨358, true, (5953/62500)⟩, ⟨29, true, (118031/1000000)⟩, ⟨489, true, (352183/1000000)⟩, ⟨15, true, (3631/10000)⟩, ⟨48, true, (88337/250000)⟩, ⟨249, true, (720949/1000000)⟩, ⟨247, false, (566559/1000000)⟩, ⟨469, true, (370649/1000000)⟩, ⟨69, true, (39277/200000)⟩, ⟨245, true, (15301/40000)⟩, ⟨456, true, (7861/40000)⟩, ⟨567, true, (50629/500000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126227702037/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 36, 37, 48, 49, 50, 52, 58, 59, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 59, 15, 78, 79, 38, 35], ⟨467, true, (39383/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [53, 60, 16, 79, 33, 66, 31], ⟨478, true, (166207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 5, 38, 78, 86, 77, 12], ⟨236, true, (12937/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 22, 75, 0, 85, 7, 34], ⟨16, true, (34553/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [53, 23, 76, 1, 33, 17, 16], ⟨69, true, (196469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 73, 26, 2, 38, 11, 68], ⟨469, true, (370697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 74, 27, 3, 15, 34, 11], ⟨568, true, (25331/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 75, 28, 4, 30, 21, 65], ⟨679, true, (111351/1000000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (111351/1000000)⟩, ⟨568, true, (25331/125000)⟩, ⟨469, true, (370697/1000000)⟩, ⟨69, true, (196469/1000000)⟩, ⟨16, true, (34553/200000)⟩, ⟨236, true, (12937/100000)⟩, ⟨478, true, (166207/1000000)⟩, ⟨467, true, (39383/250000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [42, 7, 8, 81, 41, 31], ⟨269, true, (81321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 3, 0, 82, 84, 79, 34], ⟨368, true, (10011/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [50, 67, 72, 8, 36, 21, 87], ⟨17, true, (88591/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [51, 68, 73, 9, 38, 56], ⟨247, false, (283267/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [52, 69, 74, 10, 86, 20, 36], ⟨127, true, (55939/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [53, 70, 75, 11, 46, 20], ⟨279, true, (19389/100000)⟩⟩, ⟨.polynomial 68, [14, 6], ⟨249, true, (360503/500000)⟩⟩, ⟨.polynomial 70, [94, 91, 17], ⟨48, true, (1767/5000)⟩⟩]
def state78 : List Endpoint := [⟨48, true, (1767/5000)⟩, ⟨249, true, (360503/500000)⟩, ⟨279, true, (19389/100000)⟩, ⟨127, true, (55939/250000)⟩, ⟨247, false, (283267/500000)⟩, ⟨17, true, (88591/500000)⟩, ⟨368, true, (10011/100000)⟩, ⟨269, true, (81321/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 71, [94, 5, 77], ⟨15, true, (181591/500000)⟩⟩, ⟨.polynomial 73, [13, 93, 39], ⟨18, true, (49097/125000)⟩⟩, ⟨.polynomial 93, [94, 13, 21], ⟨89, true, (50479/100000)⟩⟩, ⟨.polynomial 75, [16, 40, 87], ⟨123, true, (370861/1000000)⟩⟩, ⟨.polynomial 76, [17, 11, 38], ⟨239, true, (87173/200000)⟩⟩, ⟨.polynomial 77, [37, 8, 82], ⟨125, true, (220767/500000)⟩⟩, ⟨.polynomial 78, [94, 42, 15], ⟨258, true, (198909/500000)⟩⟩, ⟨.polynomial 80, [43, 14, 26], ⟨289, true, (480133/1000000)⟩⟩]
def state79 : List Endpoint := [⟨289, true, (480133/1000000)⟩, ⟨258, true, (198909/500000)⟩, ⟨125, true, (220767/500000)⟩, ⟨239, true, (87173/200000)⟩, ⟨123, true, (370861/1000000)⟩, ⟨89, true, (50479/100000)⟩, ⟨18, true, (49097/125000)⟩, ⟨15, true, (181591/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨289, true, (480133/1000000)⟩, ⟨258, true, (198909/500000)⟩, ⟨125, true, (220767/500000)⟩, ⟨239, true, (87173/200000)⟩, ⟨123, true, (370861/1000000)⟩, ⟨89, true, (50479/100000)⟩, ⟨18, true, (49097/125000)⟩, ⟨15, true, (181591/500000)⟩, ⟨48, true, (1767/5000)⟩, ⟨249, true, (360503/500000)⟩, ⟨279, true, (19389/100000)⟩, ⟨247, false, (283267/500000)⟩, ⟨368, true, (10011/100000)⟩, ⟨469, true, (370697/1000000)⟩, ⟨69, true, (196469/1000000)⟩, ⟨16, true, (34553/200000)⟩, ⟨236, true, (12937/100000)⟩, ⟨478, true, (166207/1000000)⟩, ⟨267, true, (20561/200000)⟩, ⟨347, true, (205397/1000000)⟩, ⟨689, true, (215321/1000000)⟩, ⟨13, true, (3631/10000)⟩, ⟨346, true, (80807/500000)⟩, ⟨129, true, (59993/500000)⟩, ⟨248, true, (6659/40000)⟩, ⟨245, true, (15301/40000)⟩, ⟨456, true, (7861/40000)⟩, ⟨567, true, (50629/500000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (64048865643/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨39, false, (5212468689/6300100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18, 19, 20, 21, 22, 24, 25, 27, 28, 41, 48, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 81, [17, 50, 45], ⟨489, true, (352207/1000000)⟩⟩, ⟨.polynomial 2, [71, 24, 70, 10, 36], ⟨29, true, (23609/200000)⟩⟩, ⟨.polynomial 84, [64, 11, 5, 26, 34], ⟨234, true, (159287/1000000)⟩⟩, ⟨.polynomial 85, [64, 13, 12, 21, 14], ⟨269, true, (20333/125000)⟩⟩, ⟨.polynomial 6, [8, 62, 66, 63, 42], ⟨138, true, (38943/250000)⟩⟩, ⟨.polynomial 8, [2, 4, 14, 63, 36], ⟨248, true, (166547/1000000)⟩⟩, ⟨.polynomial 11, [27, 61, 13, 65, 36], ⟨14, true, (157351/500000)⟩⟩, ⟨.polynomial 95, [69, 6, 7, 65, 41], ⟨389, true, (80059/500000)⟩⟩]
def state80 : List Endpoint := [⟨389, true, (80059/500000)⟩, ⟨14, true, (157351/500000)⟩, ⟨248, true, (166547/1000000)⟩, ⟨138, true, (38943/250000)⟩, ⟨269, true, (20333/125000)⟩, ⟨234, true, (159287/1000000)⟩, ⟨29, true, (23609/200000)⟩, ⟨489, true, (352207/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 14, [6, 59, 72, 17, 49], ⟨129, true, (119997/1000000)⟩⟩, ⟨.polynomial 96, [73, 8, 14, 60, 50], ⟨189, true, (20833/100000)⟩⟩, ⟨.polynomial 15, [19, 55, 10, 60, 38], ⟨279, true, (193963/1000000)⟩⟩, ⟨.polynomial 89, [67, 12, 23, 13, 6, 71, 48], ⟨168, true, (63537/500000)⟩⟩, ⟨.polynomial 25, [69, 80, 19, 28, 33, 72, 56], ⟨126, true, (18567/125000)⟩⟩, ⟨.polynomial 98, [71, 9, 12, 29, 5, 74, 44], ⟨268, true, (51107/500000)⟩⟩, ⟨.polynomial 101, [39, 70, 69, 30, 16, 36, 49], ⟨356, true, (167947/1000000)⟩⟩, ⟨.polynomial 32, [66, 31, 6, 37, 24, 71, 50], ⟨369, true, (35973/250000)⟩⟩]
def state81 : List Endpoint := [⟨369, true, (35973/250000)⟩, ⟨356, true, (167947/1000000)⟩, ⟨268, true, (51107/500000)⟩, ⟨126, true, (18567/125000)⟩, ⟨168, true, (63537/500000)⟩, ⟨279, true, (193963/1000000)⟩, ⟨189, true, (20833/100000)⟩, ⟨129, true, (119997/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 33, [10, 0, 15, 32, 25, 28, 48], ⟨346, true, (161677/1000000)⟩⟩, ⟨.polynomial 40, [10, 62, 23, 67, 25, 63, 46], ⟨79, true, (40509/250000)⟩⟩, ⟨.polynomial 41, [77, 63, 13, 68, 76, 64, 47], ⟨379, true, (27849/250000)⟩⟩, ⟨.polynomial 46, [34, 82, 7], ⟨18, true, (392839/1000000)⟩⟩, ⟨.polynomial 48, [36, 16, 4], ⟨239, true, (217963/500000)⟩⟩, ⟨.polynomial 55, [7, 17, 41], ⟨289, true, (480199/1000000)⟩⟩, ⟨.polynomial 56, [41, 3, 72], ⟨349, true, (409793/1000000)⟩⟩, ⟨.polynomial 64, [30], ⟨13, true, (181591/500000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (181591/500000)⟩, ⟨349, true, (409793/1000000)⟩, ⟨289, true, (480199/1000000)⟩, ⟨239, true, (217963/500000)⟩, ⟨18, true, (392839/1000000)⟩, ⟨379, true, (27849/250000)⟩, ⟨79, true, (40509/250000)⟩, ⟨346, true, (161677/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 80, 39, 91, 29, 16, 14], ⟨689, true, (215479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [67, 9, 39, 92, 33, 83, 24], ⟨468, true, (2616/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 73, 8, 91, 94, 86, 22], ⟨267, true, (3213/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 74, 9, 92, 93, 53, 40], ⟨467, true, (157547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [68, 75, 10, 93, 36, 81, 27], ⟨478, true, (83109/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 4, 43, 92, 100, 91, 8], ⟨236, true, (64693/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [67, 15, 90, 0, 99, 6, 37], ⟨16, true, (34559/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [67, 87, 18, 1, 40, 8, 82], ⟨469, true, (370719/1000000)⟩⟩]
def state83 : List Endpoint := [⟨469, true, (370719/1000000)⟩, ⟨16, true, (34559/200000)⟩, ⟨236, true, (64693/500000)⟩, ⟨478, true, (83109/500000)⟩, ⟨467, true, (157547/1000000)⟩, ⟨267, true, (3213/31250)⟩, ⟨468, true, (2616/15625)⟩, ⟨689, true, (215479/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨469, true, (370719/1000000)⟩, ⟨16, true, (34559/200000)⟩, ⟨236, true, (64693/500000)⟩, ⟨478, true, (83109/500000)⟩, ⟨467, true, (157547/1000000)⟩, ⟨267, true, (3213/31250)⟩, ⟨468, true, (2616/15625)⟩, ⟨689, true, (215479/1000000)⟩, ⟨13, true, (181591/500000)⟩, ⟨289, true, (480199/1000000)⟩, ⟨18, true, (392839/1000000)⟩, ⟨379, true, (27849/250000)⟩, ⟨346, true, (161677/1000000)⟩, ⟨369, true, (35973/250000)⟩, ⟨268, true, (51107/500000)⟩, ⟨126, true, (18567/125000)⟩, ⟨168, true, (63537/500000)⟩, ⟨279, true, (193963/1000000)⟩, ⟨129, true, (119997/1000000)⟩, ⟨389, true, (80059/500000)⟩, ⟨14, true, (157351/500000)⟩, ⟨248, true, (166547/1000000)⟩, ⟨249, true, (360503/500000)⟩, ⟨247, false, (283267/500000)⟩, ⟨567, true, (50629/500000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨148, false, (305659907305783/502000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (93173894875999051/126002000000000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3045711757/6300100000)⟩, ⟨124, false, (107305369497/126002000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52495630503/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120619941/251000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 41, 43, 59, 60, 61, 62, 63, 65, 66, 67, 68, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [32, 46, 15, 2, 17, 11, 36], ⟨679, true, (55683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [24, 5, 6, 51, 23, 18], ⟨269, true, (16269/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [31, 2, 0, 52, 53, 49, 21], ⟨368, true, (100121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [28, 38, 43, 6, 23, 13, 56], ⟨17, true, (177219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [29, 39, 44, 7, 25, 33], ⟨247, false, (283261/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [30, 40, 45, 8, 27, 14], ⟨279, true, (96987/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [31, 41, 46, 9, 18, 3, 19], ⟨367, true, (61347/500000)⟩⟩, ⟨.polynomial 68, [12, 6], ⟨249, true, (90129/125000)⟩⟩]
def state84 : List Endpoint := [⟨249, true, (90129/125000)⟩, ⟨367, true, (61347/500000)⟩, ⟨279, true, (96987/500000)⟩, ⟨247, false, (283261/500000)⟩, ⟨17, true, (177219/1000000)⟩, ⟨368, true, (100121/1000000)⟩, ⟨269, true, (16269/100000)⟩, ⟨679, true, (55683/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 70, [63, 60, 14], ⟨48, true, (22089/62500)⟩⟩, ⟨.polynomial 71, [63, 5, 48], ⟨15, true, (363219/1000000)⟩⟩, ⟨.polynomial 73, [11, 62, 26], ⟨18, true, (392869/1000000)⟩⟩, ⟨.polynomial 103, [13, 16, 4], ⟨237, true, (22181/62500)⟩⟩, ⟨.polynomial 80, [26, 10, 19], ⟨289, true, (480383/1000000)⟩⟩, ⟨.polynomial 81, [16, 53, 48], ⟨489, true, (176109/500000)⟩⟩, ⟨.polynomial 2, [71, 32, 70, 6, 45], ⟨29, true, (29513/250000)⟩⟩, ⟨.polynomial 85, [65, 9, 7, 20, 10], ⟨269, true, (1627/10000)⟩⟩]
def state85 : List Endpoint := [⟨269, true, (1627/10000)⟩, ⟨29, true, (29513/250000)⟩, ⟨489, true, (176109/500000)⟩, ⟨289, true, (480383/1000000)⟩, ⟨237, true, (22181/62500)⟩, ⟨18, true, (392869/1000000)⟩, ⟨15, true, (363219/1000000)⟩, ⟨48, true, (22089/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 11, [24, 61, 6, 64, 43], ⟨14, true, (78687/250000)⟩⟩, ⟨.polynomial 95, [68, 3, 4, 64, 47], ⟨389, true, (160169/1000000)⟩⟩, ⟨.polynomial 14, [3, 59, 71, 10, 52], ⟨129, true, (60001/500000)⟩⟩, ⟨.polynomial 15, [11, 54, 6, 59, 44], ⟨279, true, (24251/125000)⟩⟩, ⟨.polynomial 98, [67, 4, 6, 22, 2, 70, 48], ⟨268, true, (51117/500000)⟩⟩, ⟨.polynomial 32, [62, 23, 2, 33, 13, 67, 52], ⟨369, true, (14391/100000)⟩⟩, ⟨.polynomial 36, [79, 59, 14, 76, 7, 66, 56], ⟨257, true, (12479/100000)⟩⟩, ⟨.polynomial 40, [6, 58, 12, 63, 14, 59, 49], ⟨79, true, (162061/1000000)⟩⟩]
def state86 : List Endpoint := [⟨79, true, (162061/1000000)⟩, ⟨257, true, (12479/100000)⟩, ⟨369, true, (14391/100000)⟩, ⟨268, true, (51117/500000)⟩, ⟨279, true, (24251/125000)⟩, ⟨129, true, (60001/500000)⟩, ⟨389, true, (160169/1000000)⟩, ⟨14, true, (78687/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨79, true, (162061/1000000)⟩, ⟨257, true, (12479/100000)⟩, ⟨369, true, (14391/100000)⟩, ⟨268, true, (51117/500000)⟩, ⟨279, true, (24251/125000)⟩, ⟨269, true, (1627/10000)⟩, ⟨489, true, (176109/500000)⟩, ⟨237, true, (22181/62500)⟩, ⟨15, true, (363219/1000000)⟩, ⟨48, true, (22089/62500)⟩, ⟨249, true, (90129/125000)⟩, ⟨236, true, (64693/500000)⟩, ⟨689, true, (215479/1000000)⟩, ⟨567, true, (50629/500000)⟩, ⟨489, false, (72566072378751533/126002000000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 8, 10, 12, 14, 15, 16, 26, 31, 48, 49, 57, 59, 61, 62, 64, 66, 67, 70, 71, 73, 75, 76, 77, 78, 80, 82] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 45, [28, 0, 17], ⟨59, true, (348061/1000000)⟩⟩, ⟨.polynomial 48, [12, 6, 3], ⟨239, true, (108999/250000)⟩⟩, ⟨.polynomial 53, [3, 6, 19], ⟨259, true, (205899/500000)⟩⟩, ⟨.polynomial 55, [6, 8, 15], ⟨289, true, (480413/1000000)⟩⟩, ⟨.polynomial 64, [12], ⟨13, true, (363219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [20, 22, 5, 33, 14, 26, 11], ⟨478, true, (166223/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [20, 22, 25, 0, 16, 2], ⟨279, true, (48503/250000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (48503/250000)⟩, ⟨478, true, (166223/1000000)⟩, ⟨13, true, (363219/1000000)⟩, ⟨289, true, (480413/1000000)⟩, ⟨259, true, (205899/500000)⟩, ⟨239, true, (108999/250000)⟩, ⟨59, true, (348061/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-363219/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-22089/62500),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-108999/250000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-90129/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-205899/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-22181/62500),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-48503/250000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-348061/1000000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-50629/500000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (363219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((363219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (22089/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((22089/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (108999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((108999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (90129/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((90129/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (205899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((205899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (22181/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((22181/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (48503/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((48503/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (348061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((348061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (50629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((50629/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((66229/500000),(21461/50000)), ((126507/1000000),(376753/1000000)), ((566553/1000000),(414307/500000)), ((15183/31250),(338882887/502000000)), ((107661/200000),(414307/500000)), ((570803/1000000),(433771/500000)), ((6247/20000),(7909/15625)), ((112729/500000),(428453/1000000)), ((320519/1000000),(594901/1000000)), ((306617/500000),(433771/500000)), ((78611/100000),1), ((66229/500000),(160821/500000)), ((126507/1000000),(26051/62500)), ((412729/500000),1)]

def box0 : Box := [((31/251),(92419/200000)), ((31/251),(440499/1000000)), ((559501/1000000),(220/251)), ((476929/1000000),(338882887/502000000)), ((529671/1000000),(220/251)), ((107581/200000),(220/251)), ((152221/500000),(110777/200000)), ((43301/200000),(116487/250000)), ((13651/50000),(161721/250000)), ((586423/1000000),(220/251)), ((715409/1000000),1), ((31/251),(160821/500000)), ((31/251),(449471/1000000)), ((822631/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(92419/200000)⟩, ⟨0,5,true,(107581/200000)⟩, ⟨1,3,true,(476929/1000000)⟩, ⟨1,11,false,(160821/500000)⟩, ⟨2,1,false,(440499/1000000)⟩, ⟨2,2,true,(559501/1000000)⟩, ⟨3,12,false,(449471/1000000)⟩, ⟨3,13,true,(822631/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(92419/200000)), ((31/251),(106621/250000)), ((559501/1000000),(207847/250000)), ((476929/1000000),(338882887/502000000)), ((535303/1000000),(220/251)), ((107581/200000),(220/251)), ((152221/500000),(519921/1000000)), ((43301/200000),(221837/500000)), ((317517/1000000),(161721/250000)), ((29573/50000),(220/251)), ((12154/15625),1), ((31/251),(160821/500000)), ((31/251),(449471/1000000)), ((822631/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(535303/1000000)⟩, ⟨5,2,false,(207847/250000)⟩, ⟨5,10,true,(12154/15625)⟩, ⟨6,6,false,(519921/1000000)⟩, ⟨6,7,false,(221837/500000)⟩, ⟨7,1,false,(106621/250000)⟩, ⟨8,8,true,(317517/1000000)⟩, ⟨9,9,true,(29573/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((131377/1000000),(92419/200000)), ((31/251),(99243/250000)), ((559501/1000000),(828947/1000000)), ((476929/1000000),(338882887/502000000)), ((535303/1000000),(828947/1000000)), ((107581/200000),(108521/125000)), ((152831/500000),(519921/1000000)), ((43301/200000),(221837/500000)), ((317517/1000000),(161721/250000)), ((29573/50000),(220/251)), ((12154/15625),1), ((131377/1000000),(160821/500000)), ((31/251),(449471/1000000)), ((822631/1000000),1)]
def cutGroup2 : List Cut := [⟨10,1,false,(99243/250000)⟩, ⟨10,6,true,(152831/500000)⟩, ⟨11,4,false,(207847/250000)⟩, ⟨12,0,true,(131377/1000000)⟩, ⟨13,11,true,(131377/1000000)⟩, ⟨14,2,false,(828947/1000000)⟩, ⟨15,4,false,(828947/1000000)⟩, ⟨16,5,false,(108521/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((66171/500000),(429999/1000000)), ((31597/250000),(99243/250000)), ((559501/1000000),(828947/1000000)), ((476929/1000000),(338882887/502000000)), ((536067/1000000),(828947/1000000)), ((112331/200000),(108521/125000)), ((152831/500000),(519921/1000000)), ((43301/200000),(221837/500000)), ((317517/1000000),(161721/250000)), ((29573/50000),(220/251)), ((12154/15625),1), ((131377/1000000),(160821/500000)), ((126223/1000000),(449471/1000000)), ((822631/1000000),1)]
def cutGroup3 : List Cut := [⟨17,12,true,(126223/1000000)⟩, ⟨18,1,true,(126223/1000000)⟩, ⟨19,5,true,(112331/200000)⟩, ⟨20,0,false,(109569/250000)⟩, ⟨20,4,true,(536067/1000000)⟩, ⟨21,0,true,(66171/500000)⟩, ⟨22,1,true,(31597/250000)⟩, ⟨0,0,false,(429999/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((66171/500000),(429999/1000000)), ((31597/250000),(392951/1000000)), ((35149/62500),(828947/1000000)), ((484801/1000000),(338882887/502000000)), ((536067/1000000),(828947/1000000)), ((570511/1000000),(108521/125000)), ((152831/500000),(519921/1000000)), ((43301/200000),(221837/500000)), ((317517/1000000),(161721/250000)), ((29573/50000),(220/251)), ((12154/15625),1), ((132373/1000000),(160821/500000)), ((31597/250000),(213899/500000)), ((165069/200000),1)]
def cutGroup4 : List Cut := [⟨0,5,true,(570511/1000000)⟩, ⟨1,3,true,(484801/1000000)⟩, ⟨23,12,false,(213899/500000)⟩, ⟨24,12,true,(31597/250000)⟩, ⟨25,11,true,(132373/1000000)⟩, ⟨2,1,false,(392951/1000000)⟩, ⟨2,2,true,(35149/62500)⟩, ⟨3,13,true,(165069/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66171/500000),(429999/1000000)), ((31597/250000),(392951/1000000)), ((35149/62500),(828633/1000000)), ((484801/1000000),(338882887/502000000)), ((269093/500000),(828947/1000000)), ((570511/1000000),(867627/1000000)), ((152831/500000),(51467/100000)), ((43301/200000),(435349/1000000)), ((317517/1000000),(161721/250000)), ((29573/50000),(867627/1000000)), ((19649/25000),1), ((132373/1000000),(160821/500000)), ((31597/250000),(417149/1000000)), ((165069/200000),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(269093/500000)⟩, ⟨4,12,false,(417149/1000000)⟩, ⟨5,2,false,(828633/1000000)⟩, ⟨5,10,true,(19649/25000)⟩, ⟨26,5,false,(867627/1000000)⟩, ⟨6,6,false,(51467/100000)⟩, ⟨6,7,false,(435349/1000000)⟩, ⟨27,9,false,(867627/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66171/500000),(429999/1000000)), ((31597/250000),(15511/40000)), ((35149/62500),(828633/1000000)), ((484801/1000000),(338882887/502000000)), ((269093/500000),(828633/1000000)), ((570511/1000000),(867627/1000000)), ((312187/1000000),(51467/100000)), ((225351/1000000),(435349/1000000)), ((801/2500),(119059/200000)), ((608089/1000000),(867627/1000000)), ((19649/25000),1), ((132373/1000000),(160821/500000)), ((31597/250000),(417149/1000000)), ((165069/200000),1)]
def cutGroup6 : List Cut := [⟨8,8,true,(801/2500)⟩, ⟨28,8,false,(646611/1000000)⟩, ⟨9,9,true,(608089/1000000)⟩, ⟨29,8,false,(119059/200000)⟩, ⟨30,7,true,(225351/1000000)⟩, ⟨10,1,false,(15511/40000)⟩, ⟨10,6,true,(312187/1000000)⟩, ⟨11,4,false,(828633/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66229/500000),(429999/1000000)), ((126507/1000000),(15511/40000)), ((35149/62500),(414307/500000)), ((484801/1000000),(338882887/502000000)), ((269093/500000),(414307/500000)), ((570511/1000000),(173513/200000)), ((312187/1000000),(51467/100000)), ((225351/1000000),(435349/1000000)), ((801/2500),(119059/200000)), ((608089/1000000),(867627/1000000)), ((19649/25000),1), ((8277/62500),(160821/500000)), ((126507/1000000),(417149/1000000)), ((165069/200000),1)]
def cutGroup7 : List Cut := [⟨12,0,true,(8277/62500)⟩, ⟨13,11,true,(8277/62500)⟩, ⟨14,2,false,(414307/500000)⟩, ⟨15,4,false,(414307/500000)⟩, ⟨16,5,false,(173513/200000)⟩, ⟨17,12,true,(126507/1000000)⟩, ⟨18,1,true,(126507/1000000)⟩, ⟨21,0,true,(66229/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66229/500000),(21461/50000)), ((126507/1000000),(15511/40000)), ((562503/1000000),(414307/500000)), ((15183/31250),(338882887/502000000)), ((107661/200000),(414307/500000)), ((570803/1000000),(173513/200000)), ((312187/1000000),(51467/100000)), ((225351/1000000),(435349/1000000)), ((801/2500),(119059/200000)), ((608089/1000000),(867627/1000000)), ((19649/25000),1), ((66229/500000),(160821/500000)), ((126507/1000000),(26051/62500)), ((412729/500000),1)]
def cutGroup8 : List Cut := [⟨0,0,false,(21461/50000)⟩, ⟨0,5,true,(570803/1000000)⟩, ⟨1,3,true,(15183/31250)⟩, ⟨25,11,true,(66229/500000)⟩, ⟨2,2,true,(562503/1000000)⟩, ⟨3,13,true,(412729/500000)⟩, ⟨4,4,true,(107661/200000)⟩, ⟨4,12,false,(26051/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66229/500000),(21461/50000)), ((126507/1000000),(15511/40000)), ((566553/1000000),(414307/500000)), ((15183/31250),(338882887/502000000)), ((107661/200000),(414307/500000)), ((570803/1000000),(433771/500000)), ((312187/1000000),(7909/15625)), ((225351/1000000),(428453/1000000)), ((320519/1000000),(119059/200000)), ((306617/500000),(433771/500000)), ((78611/100000),1), ((66229/500000),(160821/500000)), ((126507/1000000),(26051/62500)), ((412729/500000),1)]
def cutGroup9 : List Cut := [⟨5,10,true,(78611/100000)⟩, ⟨26,5,false,(433771/500000)⟩, ⟨6,2,true,(566553/1000000)⟩, ⟨6,6,false,(7909/15625)⟩, ⟨6,7,false,(428453/1000000)⟩, ⟨27,9,false,(433771/500000)⟩, ⟨8,8,true,(320519/1000000)⟩, ⟨9,9,true,(306617/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨29,8,false,(594901/1000000)⟩, ⟨30,7,true,(112729/500000)⟩, ⟨10,1,false,(376753/1000000)⟩, ⟨10,6,true,(6247/20000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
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
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-120913424461/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-18955650065253/502000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-581769363/6250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-89568019261/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((10534388193/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-55084201710123/251000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-91126196187/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6648819169/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-90433035761/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1552372927/15625000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-502950323/2500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-163427168517/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((8137826171/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((793366779/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((248985597/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (319510683103/500000000000)⟩, ⟨569, false, (271905679997/500000000000)⟩, ⟨156, false, (74885856523/125000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨149, false, (29037766797/62500000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨259, false, (702107/1000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨245, false, (1315270451/1953125000)⟩, ⟨239, false, (702107/1000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨58, false, (433771/500000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨14, false, (183771/250000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨158, true, (9949681447/25000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (50884321530389/251000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (54662646413/250000000000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨289, true, (16251053353/50000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (46947431271/500000000000)⟩, ⟨127, true, (91126196187/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (162548012113/500000000000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨34, true, (166338348547/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (45263234871/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (319510683103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((319510683103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (271905679997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((271905679997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (74885856523/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((74885856523/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (272818978745273/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((272818978745273/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (29037766797/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((29037766797/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (29305570660633/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((29305570660633/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (249792636729/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((249792636729/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (414307/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((414307/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (183357226446401/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((183357226446401/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (873493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((873493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (7984818287/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((7984818287/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (702107/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((702107/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (873493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((873493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (237929859445703/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((237929859445703/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (423282573217121/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((423282573217121/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (1315270451/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((1315270451/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (702107/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((702107/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (304553655497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((304553655497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (702107/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((702107/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (237932047142909/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((237932047142909/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (433771/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((433771/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (183771/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((183771/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (304553655497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((304553655497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (433771/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((433771/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (76137611697/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((76137611697/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (411417339607/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((411417339607/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (272388971/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((272388971/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (183771/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((183771/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (193517015129/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((193517015129/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (76137611697/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((76137611697/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (414307/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((414307/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (158865689293229/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((158865689293229/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (261965203150591/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((261965203150591/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (9949681447/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-9949681447/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (50884321530389/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-50884321530389/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33877917099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33877917099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (54662646413/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-54662646413/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (250207363271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-250207363271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (85693/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-85693/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (16251053353/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-16251053353/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (46947431271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-46947431271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (91126196187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-91126196187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (538798962909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-538798962909/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (162548012113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-162548012113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (50660564109/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-50660564109/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (92134310706771/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-92134310706771/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (3465177459/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-3465177459/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (166338348547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-166338348547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (45263234871/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-45263234871/250000000000))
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (9,1,0,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(1,[346, 89]), (-1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (1,[689, 134]), (-1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(-1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 2 5 1 8
def clause : Clause := [[(-1,[125, 368]), (-1,[158, 236]), (1,[128, 356]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 1 0 8 4 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 63, 45], ⟨245, true, (194363/500000)⟩⟩, ⟨.polynomial 1, [63, 61, 39], ⟨125, true, (92063/250000)⟩⟩, ⟨.polynomial 2, [54, 49, 43], ⟨349, true, (8093/20000)⟩⟩, ⟨.polynomial 3, [85, 76, 84, 80, 29], ⟨56, true, (149743/1000000)⟩⟩, ⟨.polynomial 4, [95, 63, 93, 68, 18], ⟨29, true, (107613/1000000)⟩⟩, ⟨.polynomial 5, [71, 68, 70, 3, 20], ⟨126, true, (7829/62500)⟩⟩, ⟨.polynomial 6, [71, 67, 70, 69, 21], ⟨269, true, (33593/250000)⟩⟩, ⟨.polynomial 7, [93, 58, 90, 61, 38], ⟨358, true, (106647/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (106647/1000000)⟩, ⟨269, true, (33593/250000)⟩, ⟨126, true, (7829/62500)⟩, ⟨29, true, (107613/1000000)⟩, ⟨56, true, (149743/1000000)⟩, ⟨349, true, (8093/20000)⟩, ⟨125, true, (92063/250000)⟩, ⟨245, true, (194363/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 57, 92, 61, 37], ⟨346, true, (127199/1000000)⟩⟩, ⟨.polynomial 9, [79, 60, 77, 62, 28], ⟨138, true, (152933/1000000)⟩⟩, ⟨.polynomial 10, [78, 7, 77, 61, 29], ⟨389, true, (67071/500000)⟩⟩, ⟨.polynomial 11, [97, 49, 89, 61, 35], ⟨357, true, (83707/500000)⟩⟩, ⟨.polynomial 12, [94, 50, 90, 58, 36], ⟨457, true, (24661/250000)⟩⟩, ⟨.polynomial 13, [91, 50, 90, 51, 37], ⟨578, true, (34529/250000)⟩⟩, ⟨.polynomial 14, [99, 60, 93, 67, 21], ⟨14, true, (131217/500000)⟩⟩, ⟨.polynomial 15, [68, 53, 65, 58, 21], ⟨137, true, (97029/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (97029/500000)⟩, ⟨14, true, (131217/500000)⟩, ⟨578, true, (34529/250000)⟩, ⟨457, true, (24661/250000)⟩, ⟨357, true, (83707/500000)⟩, ⟨389, true, (67071/500000)⟩, ⟨138, true, (152933/1000000)⟩, ⟨346, true, (127199/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 58, 91, 80, 41], ⟨129, true, (114927/1000000)⟩⟩, ⟨.polynomial 17, [92, 57, 88, 59, 42], ⟨189, true, (35441/250000)⟩⟩, ⟨.polynomial 18, [82, 51, 73, 59, 21], ⟨279, true, (174379/1000000)⟩⟩, ⟨.polynomial 19, [68, 96, 67, 98, 9, 15, 49], ⟨168, true, (11581/100000)⟩⟩, ⟨.polynomial 20, [53, 102, 60, 98, 61, 97, 42], ⟨478, true, (175993/1000000)⟩⟩, ⟨.polynomial 21, [0, 96, 54, 6, 62, 97, 24], ⟨17, true, (122769/1000000)⟩⟩, ⟨.polynomial 22, [72, 95, 61, 105, 71, 99, 43], ⟨356, true, (167969/1000000)⟩⟩, ⟨.polynomial 23, [108, 86, 72, 113, 107, 21, 41], ⟨16, true, (21943/200000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (21943/200000)⟩, ⟨356, true, (167969/1000000)⟩, ⟨17, true, (122769/1000000)⟩, ⟨478, true, (175993/1000000)⟩, ⟨168, true, (11581/100000)⟩, ⟨279, true, (174379/1000000)⟩, ⟨189, true, (35441/250000)⟩, ⟨129, true, (114927/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [106, 5, 11, 19, 102, 88, 35], ⟨47, true, (49553/250000)⟩⟩, ⟨.polynomial 25, [78, 18, 74, 89, 16, 8, 41], ⟨146, true, (104259/500000)⟩⟩, ⟨.polynomial 26, [107, 16, 99, 79, 106, 75, 55], ⟨468, true, (71177/500000)⟩⟩, ⟨.polynomial 27, [101, 17, 99, 76, 100, 11, 56], ⟨678, true, (47789/500000)⟩⟩, ⟨.polynomial 28, [27, 77, 91, 81, 93, 78, 45], ⟨456, true, (218517/1000000)⟩⟩, ⟨.polynomial 29, [71, 98, 12, 20, 93, 78, 43], ⟨369, true, (62327/500000)⟩⟩, ⟨.polynomial 30, [116, 72, 109, 27, 115, 74, 37], ⟨49, true, (354241/1000000)⟩⟩, ⟨.polynomial 31, [122, 67, 0, 94, 26, 2, 43], ⟨56, true, (153751/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (153751/1000000)⟩, ⟨49, true, (354241/1000000)⟩, ⟨369, true, (62327/500000)⟩, ⟨456, true, (218517/1000000)⟩, ⟨678, true, (47789/500000)⟩, ⟨468, true, (71177/500000)⟩, ⟨146, true, (104259/500000)⟩, ⟨47, true, (49553/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [123, 67, 96, 110, 27, 19, 57], ⟨257, true, (122873/1000000)⟩⟩, ⟨.polynomial 33, [75, 90, 16, 6, 97, 13, 47], ⟨689, true, (72747/500000)⟩⟩, ⟨.polynomial 34, [100, 67, 76, 90, 17, 13, 46], ⟨178, true, (33927/200000)⟩⟩, ⟨.polynomial 35, [20, 68, 111, 76, 115, 69, 40], ⟨79, true, (130701/1000000)⟩⟩, ⟨.polynomial 36, [89, 69, 26, 77, 87, 70, 41], ⟨379, true, (59449/500000)⟩⟩, ⟨.polynomial 37, [118, 110, 10], ⟨48, true, (164177/500000)⟩⟩, ⟨.polynomial 38, [13, 2, 79], ⟨49, true, (421913/1000000)⟩⟩, ⟨.polynomial 39, [117, 17, 77], ⟨15, true, (308769/1000000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (308769/1000000)⟩, ⟨49, true, (421913/1000000)⟩, ⟨48, true, (164177/500000)⟩, ⟨379, true, (59449/500000)⟩, ⟨79, true, (130701/1000000)⟩, ⟨178, true, (33927/200000)⟩, ⟨689, true, (72747/500000)⟩, ⟨257, true, (122873/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨15, true, (308769/1000000)⟩, ⟨49, true, (421913/1000000)⟩, ⟨48, true, (164177/500000)⟩, ⟨379, true, (59449/500000)⟩, ⟨79, true, (130701/1000000)⟩, ⟨178, true, (33927/200000)⟩, ⟨689, true, (72747/500000)⟩, ⟨257, true, (122873/1000000)⟩, ⟨56, true, (153751/1000000)⟩, ⟨369, true, (62327/500000)⟩, ⟨456, true, (218517/1000000)⟩, ⟨678, true, (47789/500000)⟩, ⟨146, true, (104259/500000)⟩, ⟨16, true, (21943/200000)⟩, ⟨356, true, (167969/1000000)⟩, ⟨17, true, (122769/1000000)⟩, ⟨478, true, (175993/1000000)⟩, ⟨168, true, (11581/100000)⟩, ⟨279, true, (174379/1000000)⟩, ⟨189, true, (35441/250000)⟩, ⟨129, true, (114927/1000000)⟩, ⟨14, true, (131217/500000)⟩, ⟨578, true, (34529/250000)⟩, ⟨457, true, (24661/250000)⟩, ⟨357, true, (83707/500000)⟩, ⟨389, true, (67071/500000)⟩, ⟨138, true, (152933/1000000)⟩, ⟨346, true, (127199/1000000)⟩, ⟨358, true, (106647/1000000)⟩, ⟨269, true, (33593/250000)⟩, ⟨126, true, (7829/62500)⟩, ⟨29, true, (107613/1000000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨569, false, (271905679997/500000000000)⟩, ⟨156, false, (74885856523/125000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨149, false, (29037766797/62500000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨245, false, (1315270451/1953125000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨58, false, (433771/500000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨14, false, (183771/250000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (54662646413/250000000000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (91126196187/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨34, true, (166338348547/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (45263234871/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 81, 82, 83, 84, 89, 90, 91, 92, 93, 94, 97, 98, 100, 103, 104, 105, 106, 108, 109, 113, 115, 117, 118, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [89, 4, 65], ⟨59, true, (316701/1000000)⟩⟩, ⟨.polynomial 41, [14, 87, 18], ⟨18, true, (12741/40000)⟩⟩, ⟨.polynomial 42, [87, 82, 16], ⟨235, true, (353969/1000000)⟩⟩, ⟨.polynomial 43, [85, 83, 13], ⟨245, true, (404517/1000000)⟩⟩, ⟨.polynomial 44, [11, 83, 70], ⟨125, true, (637/1600)⟩⟩, ⟨.polynomial 45, [12, 23, 70], ⟨259, true, (97563/250000)⟩⟩, ⟨.polynomial 46, [36, 83, 23], ⟨128, true, (167037/500000)⟩⟩, ⟨.polynomial 47, [85, 84, 18], ⟨278, true, (140789/500000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (140789/500000)⟩, ⟨128, true, (167037/500000)⟩, ⟨259, true, (97563/250000)⟩, ⟨125, true, (637/1600)⟩, ⟨245, true, (404517/1000000)⟩, ⟨235, true, (353969/1000000)⟩, ⟨18, true, (12741/40000)⟩, ⟨59, true, (316701/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [85, 37, 14], ⟨289, true, (186433/500000)⟩⟩, ⟨.polynomial 49, [83, 12, 76], ⟨349, true, (107637/250000)⟩⟩, ⟨.polynomial 50, [33, 79, 76], ⟨145, true, (71161/250000)⟩⟩, ⟨.polynomial 51, [27, 78, 74], ⟨489, true, (361993/1000000)⟩⟩, ⟨.polynomial 52, [78, 34, 17], ⟨158, true, (400751/1000000)⟩⟩, ⟨.polynomial 53, [112, 69], ⟨28, true, (16377/125000)⟩⟩, ⟨.polynomial 54, [16, 76], ⟨248, true, (160857/1000000)⟩⟩, ⟨.polynomial 55, [15, 49], ⟨16, true, (31987/250000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (31987/250000)⟩, ⟨248, true, (160857/1000000)⟩, ⟨28, true, (16377/125000)⟩, ⟨158, true, (400751/1000000)⟩, ⟨489, true, (361993/1000000)⟩, ⟨145, true, (71161/250000)⟩, ⟨349, true, (107637/250000)⟩, ⟨289, true, (186433/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [15, 49], ⟨69, true, (148347/1000000)⟩⟩, ⟨.polynomial 57, [17], ⟨13, true, (308769/1000000)⟩⟩, ⟨.polynomial 58, [7], ⟨134, false, (178839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 46, 109, 112, 19, 91, 8], ⟨156, true, (327313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 47, 110, 113, 109, 44, 43], ⟨567, true, (104763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 92, 5, 114, 109, 49, 8], ⟨568, true, (212619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 31, 5, 115, 24, 95, 10], ⟨468, true, (81609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [79, 0, 109, 113, 110, 91, 42], ⟨169, true, (133237/1000000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (133237/1000000)⟩, ⟨468, true, (81609/500000)⟩, ⟨568, true, (212619/1000000)⟩, ⟨567, true, (104763/1000000)⟩, ⟨156, true, (327313/1000000)⟩, ⟨134, false, (178839/250000)⟩, ⟨13, true, (308769/1000000)⟩, ⟨69, true, (148347/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 90, 39, 113, 119, 100, 99], ⟨347, true, (246249/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [79, 91, 40, 114, 117, 53, 51], ⟨378, true, (104901/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [80, 92, 41, 115, 117, 15], ⟨457, true, (49753/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [81, 93, 42, 116, 115, 14], ⟨578, true, (69269/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 6, 114, 36, 128, 25, 112], ⟨236, true, (4839/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [81, 94, 33, 118, 125, 109, 58], ⟨267, true, (24829/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [78, 44, 110, 1, 127, 12, 30], ⟨16, true, (79379/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 102, 61, 2, 27, 107, 20], ⟨456, true, (9179/40000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (9179/40000)⟩, ⟨16, true, (79379/500000)⟩, ⟨267, true, (24829/250000)⟩, ⟨236, true, (4839/40000)⟩, ⟨578, true, (69269/500000)⟩, ⟨457, true, (49753/500000)⟩, ⟨378, true, (104901/1000000)⟩, ⟨347, true, (246249/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 103, 62, 3, 113, 22, 100], ⟨469, true, (373529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 104, 63, 4, 25, 7, 38], ⟨678, true, (144733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 105, 64, 5, 52, 37, 98], ⟨679, true, (110751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 106, 65, 6, 26, 60, 54], ⟨689, true, (21513/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [82, 4, 116, 118, 67, 37, 35], ⟨69, true, (179893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [83, 5, 117, 119, 120, 32], ⟨126, true, (12939/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [84, 6, 118, 120, 119, 32], ⟨269, true, (18717/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 51, 1, 121, 123, 112, 65], ⟨368, true, (9961/100000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (9961/100000)⟩, ⟨269, true, (18717/125000)⟩, ⟨126, true, (12939/100000)⟩, ⟨69, true, (179893/1000000)⟩, ⟨689, true, (21513/125000)⟩, ⟨679, true, (110751/1000000)⟩, ⟨678, true, (144733/1000000)⟩, ⟨469, true, (373529/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (9961/100000)⟩, ⟨269, true, (18717/125000)⟩, ⟨126, true, (12939/100000)⟩, ⟨69, true, (179893/1000000)⟩, ⟨689, true, (21513/125000)⟩, ⟨679, true, (110751/1000000)⟩, ⟨678, true, (144733/1000000)⟩, ⟨469, true, (373529/1000000)⟩, ⟨456, true, (9179/40000)⟩, ⟨16, true, (79379/500000)⟩, ⟨267, true, (24829/250000)⟩, ⟨236, true, (4839/40000)⟩, ⟨578, true, (69269/500000)⟩, ⟨457, true, (49753/500000)⟩, ⟨347, true, (246249/1000000)⟩, ⟨169, true, (133237/1000000)⟩, ⟨468, true, (81609/500000)⟩, ⟨568, true, (212619/1000000)⟩, ⟨567, true, (104763/1000000)⟩, ⟨156, true, (327313/1000000)⟩, ⟨134, false, (178839/250000)⟩, ⟨13, true, (308769/1000000)⟩, ⟨248, true, (160857/1000000)⟩, ⟨28, true, (16377/125000)⟩, ⟨489, true, (361993/1000000)⟩, ⟨289, true, (186433/500000)⟩, ⟨128, true, (167037/500000)⟩, ⟨18, true, (12741/40000)⟩, ⟨379, true, (59449/500000)⟩, ⟨257, true, (122873/1000000)⟩, ⟨369, true, (62327/500000)⟩, ⟨356, true, (167969/1000000)⟩, ⟨478, true, (175993/1000000)⟩, ⟨168, true, (11581/100000)⟩, ⟨129, true, (114927/1000000)⟩, ⟨14, true, (131217/500000)⟩, ⟨357, true, (83707/500000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨149, false, (29037766797/62500000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨14, false, (183771/250000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨34, true, (166338348547/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (45263234871/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 31, 33, 38, 43, 47, 49, 54, 56, 57, 60, 61, 64, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 67, 70, 13, 95, 94, 93], ⟨27, true, (9001/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 68, 71, 14, 92, 91, 22], ⟨37, true, (7179/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 67, 70, 72, 89, 11, 5], ⟨67, true, (30889/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [41, 67, 71, 35, 38, 30, 87], ⟨17, true, (160587/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [42, 68, 72, 36, 26, 50], ⟨247, false, (109403/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [43, 69, 73, 37, 86, 31, 39], ⟨127, true, (224963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [44, 70, 74, 38, 85, 31], ⟨279, true, (91283/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 71, 73, 19, 38, 7, 37], ⟨367, true, (28747/250000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (28747/250000)⟩, ⟨279, true, (91283/500000)⟩, ⟨127, true, (224963/1000000)⟩, ⟨247, false, (109403/200000)⟩, ⟨17, true, (160587/1000000)⟩, ⟨67, true, (30889/250000)⟩, ⟨37, true, (7179/20000)⟩, ⟨27, true, (9001/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 72, 74, 20, 27, 41, 23], ⟨167, true, (150369/1000000)⟩⟩, ⟨.polynomial 59, [78, 47], ⟨189, true, (98511/500000)⟩⟩, ⟨.polynomial 60, [20, 15], ⟨249, true, (716917/1000000)⟩⟩, ⟨.polynomial 61, [100, 20, 83], ⟨13, true, (172379/500000)⟩⟩, ⟨.polynomial 62, [99, 95, 28], ⟨48, true, (174609/500000)⟩⟩, ⟨.polynomial 63, [99, 9, 80], ⟨15, true, (346587/1000000)⟩⟩, ⟨.polynomial 64, [23, 97, 47], ⟨18, true, (22973/62500)⟩⟩, ⟨.polynomial 65, [12, 98, 21], ⟨78, true, (361289/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (361289/1000000)⟩, ⟨18, true, (22973/62500)⟩, ⟨15, true, (346587/1000000)⟩, ⟨48, true, (174609/500000)⟩, ⟨13, true, (172379/500000)⟩, ⟨249, true, (716917/1000000)⟩, ⟨189, true, (98511/500000)⟩, ⟨167, true, (150369/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [27, 18, 88], ⟨123, true, (68673/200000)⟩⟩, ⟨.polynomial 67, [28, 27, 9], ⟨237, true, (335279/1000000)⟩⟩, ⟨.polynomial 68, [29, 19, 48], ⟨239, true, (79073/200000)⟩⟩, ⟨.polynomial 0, [99, 97, 27], ⟨245, true, (16619/40000)⟩⟩, ⟨.polynomial 1, [49, 14, 87], ⟨125, true, (110209/250000)⟩⟩, ⟨.polynomial 69, [99, 98, 38], ⟨258, true, (398619/1000000)⟩⟩, ⟨.polynomial 70, [32, 99, 28], ⟨278, true, (337049/1000000)⟩⟩, ⟨.polynomial 71, [100, 24, 27], ⟨289, true, (10371/25000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (10371/25000)⟩, ⟨278, true, (337049/1000000)⟩, ⟨258, true, (398619/1000000)⟩, ⟨125, true, (110209/250000)⟩, ⟨245, true, (16619/40000)⟩, ⟨239, true, (79073/200000)⟩, ⟨237, true, (335279/1000000)⟩, ⟨123, true, (68673/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [38, 52, 92], ⟨349, true, (458147/1000000)⟩⟩, ⟨.polynomial 72, [38, 95, 92], ⟨145, true, (142753/500000)⟩⟩, ⟨.polynomial 73, [93, 44, 17], ⟨156, true, (87033/250000)⟩⟩, ⟨.polynomial 4, [122, 61, 120, 16, 75], ⟨29, true, (1171/10000)⟩⟩, ⟨.polynomial 74, [110, 17, 9, 50, 72], ⟨234, true, (149137/1000000)⟩⟩, ⟨.polynomial 75, [109, 22, 18, 39, 24], ⟨269, true, (80601/500000)⟩⟩, ⟨.polynomial 9, [13, 104, 112, 105, 81], ⟨138, true, (82781/500000)⟩⟩, ⟨.polynomial 76, [13, 105, 113, 45, 82], ⟨378, true, (14263/125000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (14263/125000)⟩, ⟨138, true, (82781/500000)⟩, ⟨269, true, (80601/500000)⟩, ⟨234, true, (149137/1000000)⟩, ⟨29, true, (1171/10000)⟩, ⟨156, true, (87033/250000)⟩, ⟨145, true, (142753/500000)⟩, ⟨349, true, (458147/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (14263/125000)⟩, ⟨138, true, (82781/500000)⟩, ⟨269, true, (80601/500000)⟩, ⟨234, true, (149137/1000000)⟩, ⟨29, true, (1171/10000)⟩, ⟨156, true, (87033/250000)⟩, ⟨145, true, (142753/500000)⟩, ⟨349, true, (458147/1000000)⟩, ⟨289, true, (10371/25000)⟩, ⟨278, true, (337049/1000000)⟩, ⟨258, true, (398619/1000000)⟩, ⟨125, true, (110209/250000)⟩, ⟨245, true, (16619/40000)⟩, ⟨239, true, (79073/200000)⟩, ⟨78, true, (361289/1000000)⟩, ⟨18, true, (22973/62500)⟩, ⟨15, true, (346587/1000000)⟩, ⟨48, true, (174609/500000)⟩, ⟨13, true, (172379/500000)⟩, ⟨249, true, (716917/1000000)⟩, ⟨189, true, (98511/500000)⟩, ⟨247, false, (109403/200000)⟩, ⟨17, true, (160587/1000000)⟩, ⟨37, true, (7179/20000)⟩, ⟨27, true, (9001/62500)⟩, ⟨368, true, (9961/100000)⟩, ⟨69, true, (179893/1000000)⟩, ⟨678, true, (144733/1000000)⟩, ⟨469, true, (373529/1000000)⟩, ⟨16, true, (79379/500000)⟩, ⟨267, true, (24829/250000)⟩, ⟨236, true, (4839/40000)⟩, ⟨468, true, (81609/500000)⟩, ⟨568, true, (212619/1000000)⟩, ⟨134, false, (178839/250000)⟩, ⟨28, true, (16377/125000)⟩, ⟨489, true, (361993/1000000)⟩, ⟨369, true, (62327/500000)⟩, ⟨357, true, (83707/500000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨14, false, (183771/250000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 27, 28, 30, 31, 32, 35, 38, 39, 41, 42, 43, 48, 49, 52, 55, 56, 62, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [81, 7, 13, 75, 52], ⟨389, true, (10467/62500)⟩⟩, ⟨.polynomial 77, [78, 2, 76, 75, 35], ⟨358, true, (55067/500000)⟩⟩, ⟨.polynomial 78, [5, 38, 21, 77, 46], ⟨248, true, (41293/250000)⟩⟩, ⟨.polynomial 12, [90, 71, 88, 9, 59], ⟨457, true, (99637/1000000)⟩⟩, ⟨.polynomial 14, [22, 10, 20, 80, 47], ⟨14, true, (328099/1000000)⟩⟩, ⟨.polynomial 79, [23, 75, 88, 81, 64], ⟨139, true, (97081/500000)⟩⟩, ⟨.polynomial 80, [82, 11, 79, 12, 49], ⟨146, true, (242287/1000000)⟩⟩, ⟨.polynomial 81, [42, 82, 24, 88, 55], ⟨38, true, (9423/100000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (9423/100000)⟩, ⟨146, true, (242287/1000000)⟩, ⟨139, true, (97081/500000)⟩, ⟨14, true, (328099/1000000)⟩, ⟨457, true, (99637/1000000)⟩, ⟨248, true, (41293/250000)⟩, ⟨358, true, (55067/500000)⟩, ⟨389, true, (10467/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [12, 78, 91, 27, 65], ⟨129, true, (60367/500000)⟩⟩, ⟨.polynomial 18, [28, 74, 17, 78, 49], ⟨279, true, (193671/1000000)⟩⟩, ⟨.polynomial 20, [75, 97, 46, 95, 79, 94, 65], ⟨478, true, (23583/125000)⟩⟩, ⟨.polynomial 82, [39, 3, 48, 28, 18, 93, 64], ⟨346, true, (69931/500000)⟩⟩, ⟨.polynomial 22, [86, 94, 17, 4, 85, 96, 66], ⟨356, true, (88649/500000)⟩⟩, ⟨.polynomial 83, [86, 23, 38, 24, 14, 91, 64], ⟨168, true, (137273/1000000)⟩⟩, ⟨.polynomial 84, [88, 104, 30, 45, 32, 92, 76], ⟨126, true, (150131/1000000)⟩⟩, ⟨.polynomial 85, [90, 17, 51, 46, 14, 94, 59], ⟨268, true, (10179/100000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (10179/100000)⟩, ⟨126, true, (150131/1000000)⟩, ⟨168, true, (137273/1000000)⟩, ⟨356, true, (88649/500000)⟩, ⟨346, true, (69931/500000)⟩, ⟨478, true, (23583/125000)⟩, ⟨279, true, (193671/1000000)⟩, ⟨129, true, (60367/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [48, 10, 52, 89, 44, 17, 50], ⟨689, true, (177811/1000000)⟩⟩, ⟨.polynomial 29, [87, 48, 8, 5, 36, 90, 66], ⟨369, true, (139127/1000000)⟩⟩, ⟨.polynomial 87, [15, 0, 54, 49, 37, 43, 63], ⟨346, true, (158197/1000000)⟩⟩, ⟨.polynomial 88, [104, 55, 33, 91, 103, 88, 76], ⟨578, true, (69503/500000)⟩⟩, ⟨.polynomial 32, [112, 87, 39, 105, 24, 16, 77], ⟨257, true, (63371/500000)⟩⟩, ⟨.polynomial 34, [101, 86, 91, 30, 12, 10, 68], ⟨178, true, (95549/500000)⟩⟩, ⟨.polynomial 35, [17, 87, 37, 91, 39, 88, 63], ⟨79, true, (83229/500000)⟩⟩, ⟨.polynomial 36, [99, 88, 24, 92, 98, 89, 64], ⟨379, true, (12091/100000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (12091/100000)⟩, ⟨79, true, (83229/500000)⟩, ⟨178, true, (95549/500000)⟩, ⟨257, true, (63371/500000)⟩, ⟨578, true, (69503/500000)⟩, ⟨346, true, (158197/1000000)⟩, ⟨369, true, (139127/1000000)⟩, ⟨689, true, (177811/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [112, 110, 5], ⟨34, true, (344197/1000000)⟩⟩, ⟨.polynomial 90, [113, 51, 7], ⟨39, true, (20601/50000)⟩⟩, ⟨.polynomial 40, [111, 3, 93], ⟨59, true, (176229/500000)⟩⟩, ⟨.polynomial 41, [56, 109, 13], ⟨18, true, (389031/1000000)⟩⟩, ⟨.polynomial 91, [110, 54, 11], ⟨89, true, (28169/62500)⟩⟩, ⟨.polynomial 92, [60, 31, 11], ⟨239, true, (52663/125000)⟩⟩, ⟨.polynomial 93, [108, 14, 63], ⟨258, true, (407409/1000000)⟩⟩, ⟨.polynomial 46, [16, 15, 17], ⟨128, true, (194597/500000)⟩⟩]
def state17 : List Endpoint := [⟨128, true, (194597/500000)⟩, ⟨258, true, (407409/1000000)⟩, ⟨239, true, (52663/125000)⟩, ⟨89, true, (28169/62500)⟩, ⟨18, true, (389031/1000000)⟩, ⟨59, true, (176229/500000)⟩, ⟨39, true, (20601/50000)⟩, ⟨34, true, (344197/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [62, 16, 59], ⟨278, true, (345839/1000000)⟩⟩, ⟨.polynomial 48, [17, 35, 16], ⟨289, true, (440803/1000000)⟩⟩, ⟨.polynomial 50, [30, 105, 102], ⟨145, true, (285637/1000000)⟩⟩, ⟨.polynomial 51, [24, 104, 100], ⟨489, true, (46833/125000)⟩⟩, ⟨.polynomial 52, [104, 16, 14], ⟨158, true, (6611/15625)⟩⟩, ⟨.polynomial 54, [54, 101], ⟨248, true, (85539/500000)⟩⟩, ⟨.polynomial 57, [54], ⟨13, true, (346587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [102, 20, 125, 127, 124, 77, 35], ⟨567, true, (104909/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (104909/1000000)⟩, ⟨13, true, (346587/1000000)⟩, ⟨248, true, (85539/500000)⟩, ⟨158, true, (6611/15625)⟩, ⟨489, true, (46833/125000)⟩, ⟨145, true, (285637/1000000)⟩, ⟨289, true, (440803/1000000)⟩, ⟨278, true, (345839/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [101, 113, 69, 128, 11, 39, 60], ⟨689, true, (53807/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [101, 23, 67, 129, 58, 116, 5], ⟨468, true, (172891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [100, 0, 124, 128, 125, 112, 62], ⟨169, true, (35677/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [99, 111, 65, 128, 18, 120, 119], ⟨347, true, (31001/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [100, 112, 66, 129, 131, 9], ⟨457, true, (99657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [101, 113, 67, 130, 129, 8], ⟨578, true, (141951/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [101, 113, 23, 131, 138, 58, 65], ⟨247, true, (191579/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [102, 114, 24, 132, 137, 125, 49], ⟨267, true, (103413/1000000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (103413/1000000)⟩, ⟨247, true, (191579/500000)⟩, ⟨578, true, (141951/1000000)⟩, ⟨457, true, (99657/1000000)⟩, ⟨347, true, (31001/125000)⟩, ⟨169, true, (35677/250000)⟩, ⟨468, true, (172891/1000000)⟩, ⟨689, true, (53807/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨267, true, (103413/1000000)⟩, ⟨247, true, (191579/500000)⟩, ⟨578, true, (141951/1000000)⟩, ⟨457, true, (99657/1000000)⟩, ⟨347, true, (31001/125000)⟩, ⟨169, true, (35677/250000)⟩, ⟨468, true, (172891/1000000)⟩, ⟨689, true, (53807/250000)⟩, ⟨567, true, (104909/1000000)⟩, ⟨13, true, (346587/1000000)⟩, ⟨248, true, (85539/500000)⟩, ⟨158, true, (6611/15625)⟩, ⟨489, true, (46833/125000)⟩, ⟨145, true, (285637/1000000)⟩, ⟨289, true, (440803/1000000)⟩, ⟨278, true, (345839/1000000)⟩, ⟨128, true, (194597/500000)⟩, ⟨258, true, (407409/1000000)⟩, ⟨239, true, (52663/125000)⟩, ⟨18, true, (389031/1000000)⟩, ⟨59, true, (176229/500000)⟩, ⟨39, true, (20601/50000)⟩, ⟨379, true, (12091/100000)⟩, ⟨178, true, (95549/500000)⟩, ⟨257, true, (63371/500000)⟩, ⟨346, true, (158197/1000000)⟩, ⟨369, true, (139127/1000000)⟩, ⟨268, true, (10179/100000)⟩, ⟨126, true, (150131/1000000)⟩, ⟨168, true, (137273/1000000)⟩, ⟨356, true, (88649/500000)⟩, ⟨478, true, (23583/125000)⟩, ⟨279, true, (193671/1000000)⟩, ⟨129, true, (60367/500000)⟩, ⟨146, true, (242287/1000000)⟩, ⟨139, true, (97081/500000)⟩, ⟨14, true, (328099/1000000)⟩, ⟨358, true, (55067/500000)⟩, ⟨389, true, (10467/62500)⟩, ⟨378, true, (14263/125000)⟩, ⟨138, true, (82781/500000)⟩, ⟨29, true, (1171/10000)⟩, ⟨156, true, (87033/250000)⟩, ⟨245, true, (16619/40000)⟩, ⟨15, true, (346587/1000000)⟩, ⟨249, true, (716917/1000000)⟩, ⟨189, true, (98511/500000)⟩, ⟨247, false, (109403/200000)⟩, ⟨37, true, (7179/20000)⟩, ⟨27, true, (9001/62500)⟩, ⟨69, true, (179893/1000000)⟩, ⟨28, true, (16377/125000)⟩, ⟨357, true, (83707/500000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 48, 49, 52, 53, 60, 64, 67, 68, 69, 71, 72, 74, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 7, 50, 95, 106, 94, 18], ⟨236, true, (128193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [66, 31, 92, 0, 105, 10, 45], ⟨16, true, (17289/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 32, 93, 1, 51, 50, 100], ⟨67, true, (14111/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [68, 33, 94, 2, 44, 24, 23], ⟨69, true, (199137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 90, 32, 3, 47, 94, 17], ⟨456, true, (232699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [69, 91, 33, 4, 6, 9, 89], ⟨467, true, (175507/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 92, 34, 5, 23, 43, 17], ⟨568, true, (22139/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 93, 35, 6, 22, 46, 30], ⟨678, true, (16569/100000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (16569/100000)⟩, ⟨568, true, (22139/100000)⟩, ⟨467, true, (175507/1000000)⟩, ⟨456, true, (232699/1000000)⟩, ⟨69, true, (199137/1000000)⟩, ⟨67, true, (14111/100000)⟩, ⟨16, true, (17289/100000)⟩, ⟨236, true, (128193/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 94, 36, 7, 40, 30, 87], ⟨679, true, (115249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 95, 37, 8, 23, 47, 55], ⟨689, true, (215423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 44, 38, 102, 104, 98, 50], ⟨368, true, (101003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [58, 5, 11, 103, 56, 43], ⟨269, true, (168459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 94, 44, 13, 106, 100, 50], ⟨378, true, (125667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 91, 95, 44, 49, 32, 109], ⟨17, true, (183889/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [68, 92, 96, 45, 24, 75], ⟨247, false, (272633/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [69, 93, 97, 46, 108, 31, 48], ⟨127, true, (47643/200000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (47643/200000)⟩, ⟨247, false, (272633/500000)⟩, ⟨17, true, (183889/1000000)⟩, ⟨378, true, (125667/1000000)⟩, ⟨269, true, (168459/1000000)⟩, ⟨368, true, (101003/1000000)⟩, ⟨689, true, (215423/1000000)⟩, ⟨679, true, (115249/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [70, 94, 98, 47, 61, 30], ⟨279, true, (99057/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [71, 95, 99, 48, 106, 57, 52], ⟨137, true, (29099/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [71, 96, 98, 20, 60, 47, 23], ⟨167, true, (169167/1000000)⟩⟩, ⟨.polynomial 60, [19, 10], ⟨249, true, (90689/125000)⟩⟩, ⟨.polynomial 61, [121, 18, 106], ⟨13, true, (35889/100000)⟩⟩, ⟨.polynomial 62, [120, 116, 27], ⟨48, true, (358891/1000000)⟩⟩, ⟨.polynomial 63, [120, 8, 103], ⟨15, true, (369889/1000000)⟩⟩, ⟨.polynomial 64, [21, 118, 52], ⟨18, true, (403163/1000000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (403163/1000000)⟩, ⟨15, true, (369889/1000000)⟩, ⟨48, true, (358891/1000000)⟩, ⟨13, true, (35889/100000)⟩, ⟨249, true, (90689/125000)⟩, ⟨167, true, (169167/1000000)⟩, ⟨137, true, (29099/125000)⟩, ⟨279, true, (99057/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨18, true, (403163/1000000)⟩, ⟨15, true, (369889/1000000)⟩, ⟨48, true, (358891/1000000)⟩, ⟨13, true, (35889/100000)⟩, ⟨249, true, (90689/125000)⟩, ⟨167, true, (169167/1000000)⟩, ⟨137, true, (29099/125000)⟩, ⟨279, true, (99057/500000)⟩, ⟨127, true, (47643/200000)⟩, ⟨247, false, (272633/500000)⟩, ⟨17, true, (183889/1000000)⟩, ⟨378, true, (125667/1000000)⟩, ⟨269, true, (168459/1000000)⟩, ⟨368, true, (101003/1000000)⟩, ⟨689, true, (215423/1000000)⟩, ⟨678, true, (16569/100000)⟩, ⟨568, true, (22139/100000)⟩, ⟨456, true, (232699/1000000)⟩, ⟨69, true, (199137/1000000)⟩, ⟨67, true, (14111/100000)⟩, ⟨16, true, (17289/100000)⟩, ⟨236, true, (128193/1000000)⟩, ⟨267, true, (103413/1000000)⟩, ⟨247, true, (191579/500000)⟩, ⟨457, true, (99657/1000000)⟩, ⟨347, true, (31001/125000)⟩, ⟨567, true, (104909/1000000)⟩, ⟨248, true, (85539/500000)⟩, ⟨489, true, (46833/125000)⟩, ⟨379, true, (12091/100000)⟩, ⟨257, true, (63371/500000)⟩, ⟨346, true, (158197/1000000)⟩, ⟨369, true, (139127/1000000)⟩, ⟨268, true, (10179/100000)⟩, ⟨126, true, (150131/1000000)⟩, ⟨356, true, (88649/500000)⟩, ⟨129, true, (60367/500000)⟩, ⟨28, true, (16377/125000)⟩, ⟨357, true, (83707/500000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨248, false, (237929859445703/502000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨18, false, (183771/250000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (50660564109/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 34, 36, 46, 48, 49, 50, 51, 52, 54, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 65, [19, 81, 15], ⟨78, true, (1999/5000)⟩⟩, ⟨.polynomial 94, [82, 19, 15], ⟨89, true, (12689/25000)⟩⟩, ⟨.polynomial 95, [23, 79, 37], ⟨235, true, (398491/1000000)⟩⟩, ⟨.polynomial 66, [24, 37, 75], ⟨123, true, (92831/250000)⟩⟩, ⟨.polynomial 68, [25, 16, 36], ⟨239, true, (435779/1000000)⟩⟩, ⟨.polynomial 0, [83, 82, 22], ⟨245, true, (418699/1000000)⟩⟩, ⟨.polynomial 1, [36, 14, 73], ⟨125, true, (457957/1000000)⟩⟩, ⟨.polynomial 69, [84, 40, 23], ⟨258, true, (20809/50000)⟩⟩]
def state23 : List Endpoint := [⟨258, true, (20809/50000)⟩, ⟨125, true, (457957/1000000)⟩, ⟨245, true, (418699/1000000)⟩, ⟨239, true, (435779/1000000)⟩, ⟨123, true, (92831/250000)⟩, ⟨235, true, (398491/1000000)⟩, ⟨89, true, (12689/25000)⟩, ⟨78, true, (1999/5000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [30, 41, 23], ⟨278, true, (370893/1000000)⟩⟩, ⟨.polynomial 71, [42, 21, 23], ⟨289, true, (60709/125000)⟩⟩, ⟨.polynomial 2, [35, 39, 78], ⟨349, true, (230959/500000)⟩⟩, ⟨.polynomial 72, [35, 81, 78], ⟨145, true, (285657/1000000)⟩⟩, ⟨.polynomial 73, [79, 38, 17], ⟨156, true, (91769/250000)⟩⟩, ⟨.polynomial 4, [104, 49, 103, 17, 62], ⟨29, true, (119969/1000000)⟩⟩, ⟨.polynomial 74, [94, 18, 9, 41, 59], ⟨234, true, (81297/500000)⟩⟩, ⟨.polynomial 75, [93, 22, 19, 37, 24], ⟨269, true, (171387/1000000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (171387/1000000)⟩, ⟨234, true, (81297/500000)⟩, ⟨29, true, (119969/1000000)⟩, ⟨156, true, (91769/250000)⟩, ⟨145, true, (285657/1000000)⟩, ⟨349, true, (230959/500000)⟩, ⟨289, true, (60709/125000)⟩, ⟨278, true, (370893/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 96, [13, 90, 96, 92, 68], ⟨358, true, (55909/500000)⟩⟩, ⟨.polynomial 9, [13, 91, 97, 92, 69], ⟨138, true, (21381/125000)⟩⟩, ⟨.polynomial 10, [98, 7, 13, 92, 70], ⟨389, true, (88071/500000)⟩⟩, ⟨.polynomial 78, [4, 47, 23, 93, 63], ⟨248, true, (35151/200000)⟩⟩, ⟨.polynomial 12, [106, 87, 104, 8, 76], ⟨457, true, (4983/50000)⟩⟩, ⟨.polynomial 14, [24, 9, 22, 96, 64], ⟨14, true, (173553/500000)⟩⟩, ⟨.polynomial 81, [59, 96, 24, 102, 70], ⟨38, true, (1502/15625)⟩⟩, ⟨.polynomial 16, [9, 92, 105, 27, 80], ⟨129, true, (61339/500000)⟩⟩]
def state25 : List Endpoint := [⟨129, true, (61339/500000)⟩, ⟨38, true, (1502/15625)⟩, ⟨14, true, (173553/500000)⟩, ⟨457, true, (4983/50000)⟩, ⟨248, true, (35151/200000)⟩, ⟨389, true, (88071/500000)⟩, ⟨138, true, (21381/125000)⟩, ⟨358, true, (55909/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [106, 52, 22, 93, 81], ⟨189, true, (42889/200000)⟩⟩, ⟨.polynomial 97, [20, 94, 1, 14, 72], ⟨139, true, (40813/200000)⟩⟩, ⟨.polynomial 18, [30, 90, 16, 94, 66], ⟨279, true, (207263/1000000)⟩⟩, ⟨.polynomial 20, [91, 113, 55, 111, 95, 110, 82], ⟨478, true, (190599/1000000)⟩⟩, ⟨.polynomial 22, [101, 109, 15, 5, 100, 111, 82], ⟨356, true, (90337/500000)⟩⟩, ⟨.polynomial 83, [101, 21, 42, 22, 11, 106, 80], ⟨168, true, (143663/1000000)⟩⟩, ⟨.polynomial 84, [103, 119, 31, 51, 33, 107, 91], ⟨126, true, (158341/1000000)⟩⟩, ⟨.polynomial 85, [105, 15, 59, 52, 12, 109, 75], ⟨268, true, (109991/1000000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (109991/1000000)⟩, ⟨126, true, (158341/1000000)⟩, ⟨168, true, (143663/1000000)⟩, ⟨356, true, (90337/500000)⟩, ⟨478, true, (190599/1000000)⟩, ⟨279, true, (207263/1000000)⟩, ⟨139, true, (40813/200000)⟩, ⟨189, true, (42889/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 98, [110, 38, 54, 107, 55, 104, 82], ⟨467, true, (44751/250000)⟩⟩, ⟨.polynomial 29, [102, 54, 9, 64, 37, 105, 82], ⟨369, true, (72727/500000)⟩⟩, ⟨.polynomial 87, [14, 0, 62, 55, 38, 47, 79], ⟨346, true, (168143/1000000)⟩⟩, ⟨.polynomial 88, [119, 63, 34, 106, 118, 103, 92], ⟨578, true, (144791/1000000)⟩⟩, ⟨.polynomial 99, [127, 23, 14, 113, 126, 53, 85], ⟨56, true, (185409/1000000)⟩⟩, ⟨.polynomial 32, [128, 103, 41, 121, 23, 16, 94], ⟨257, true, (2001/15625)⟩⟩, ⟨.polynomial 34, [117, 102, 107, 29, 14, 10, 85], ⟨178, true, (1013/5000)⟩⟩, ⟨.polynomial 35, [17, 103, 39, 107, 41, 104, 80], ⟨79, true, (176697/1000000)⟩⟩]
def state27 : List Endpoint := [⟨79, true, (176697/1000000)⟩, ⟨178, true, (1013/5000)⟩, ⟨257, true, (2001/15625)⟩, ⟨56, true, (185409/1000000)⟩, ⟨578, true, (144791/1000000)⟩, ⟨346, true, (168143/1000000)⟩, ⟨369, true, (72727/500000)⟩, ⟨467, true, (44751/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨79, true, (176697/1000000)⟩, ⟨178, true, (1013/5000)⟩, ⟨257, true, (2001/15625)⟩, ⟨56, true, (185409/1000000)⟩, ⟨578, true, (144791/1000000)⟩, ⟨346, true, (168143/1000000)⟩, ⟨369, true, (72727/500000)⟩, ⟨467, true, (44751/250000)⟩, ⟨268, true, (109991/1000000)⟩, ⟨126, true, (158341/1000000)⟩, ⟨168, true, (143663/1000000)⟩, ⟨356, true, (90337/500000)⟩, ⟨478, true, (190599/1000000)⟩, ⟨279, true, (207263/1000000)⟩, ⟨139, true, (40813/200000)⟩, ⟨189, true, (42889/200000)⟩, ⟨129, true, (61339/500000)⟩, ⟨14, true, (173553/500000)⟩, ⟨457, true, (4983/50000)⟩, ⟨389, true, (88071/500000)⟩, ⟨138, true, (21381/125000)⟩, ⟨358, true, (55909/500000)⟩, ⟨269, true, (171387/1000000)⟩, ⟨29, true, (119969/1000000)⟩, ⟨156, true, (91769/250000)⟩, ⟨245, true, (418699/1000000)⟩, ⟨89, true, (12689/25000)⟩, ⟨15, true, (369889/1000000)⟩, ⟨48, true, (358891/1000000)⟩, ⟨249, true, (90689/125000)⟩, ⟨247, false, (272633/500000)⟩, ⟨17, true, (183889/1000000)⟩, ⟨378, true, (125667/1000000)⟩, ⟨689, true, (215423/1000000)⟩, ⟨678, true, (16569/100000)⟩, ⟨568, true, (22139/100000)⟩, ⟨69, true, (199137/1000000)⟩, ⟨16, true, (17289/100000)⟩, ⟨236, true, (128193/1000000)⟩, ⟨267, true, (103413/1000000)⟩, ⟨347, true, (31001/125000)⟩, ⟨28, true, (16377/125000)⟩, ⟨357, true, (83707/500000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨34, false, (158865689293229/251000000000000)⟩, ⟨24, false, (261965203150591/502000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 34, 38, 41, 42, 44, 49, 50, 51, 54, 55, 56, 58, 60, 61, 62, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [77, 66, 20, 70, 76, 67, 45], ⟨379, true, (15223/125000)⟩⟩, ⟨.polynomial 89, [89, 87, 6], ⟨34, true, (354143/1000000)⟩⟩, ⟨.polynomial 90, [90, 38, 8], ⟨39, true, (437591/1000000)⟩⟩, ⟨.polynomial 40, [88, 3, 71], ⟨59, true, (362697/1000000)⟩⟩, ⟨.polynomial 41, [41, 87, 14], ⟨18, true, (409553/1000000)⟩⟩, ⟨.polynomial 92, [43, 27, 11], ⟨239, true, (222517/500000)⟩⟩, ⟨.polynomial 93, [85, 14, 41], ⟨258, true, (424381/1000000)⟩⟩, ⟨.polynomial 46, [16, 15, 17], ⟨128, true, (82399/200000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (82399/200000)⟩, ⟨258, true, (424381/1000000)⟩, ⟨239, true, (222517/500000)⟩, ⟨18, true, (409553/1000000)⟩, ⟨59, true, (362697/1000000)⟩, ⟨39, true, (437591/1000000)⟩, ⟨34, true, (354143/1000000)⟩, ⟨379, true, (15223/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [47, 16, 42], ⟨278, true, (189547/500000)⟩⟩, ⟨.polynomial 48, [17, 31, 42], ⟨289, true, (496801/1000000)⟩⟩, ⟨.polynomial 49, [50, 9, 80], ⟨349, true, (57849/125000)⟩⟩, ⟨.polynomial 50, [29, 83, 80], ⟨145, true, (14283/50000)⟩⟩, ⟨.polynomial 51, [24, 82, 78], ⟨489, true, (376599/1000000)⟩⟩, ⟨.polynomial 52, [82, 17, 14], ⟨158, true, (440391/1000000)⟩⟩, ⟨.polynomial 54, [42, 79], ⟨248, true, (21977/125000)⟩⟩, ⟨.polynomial 57, [42], ⟨13, true, (369889/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (369889/1000000)⟩, ⟨248, true, (21977/125000)⟩, ⟨158, true, (440391/1000000)⟩, ⟨489, true, (376599/1000000)⟩, ⟨145, true, (14283/50000)⟩, ⟨349, true, (57849/125000)⟩, ⟨289, true, (496801/1000000)⟩, ⟨278, true, (189547/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [80, 21, 102, 104, 101, 58, 34], ⟨567, true, (6557/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [79, 91, 54, 105, 43, 36, 32], ⟨689, true, (14537/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 24, 54, 106, 46, 94, 5], ⟨468, true, (44259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [79, 0, 102, 105, 103, 90, 34], ⟨169, true, (72847/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 89, 51, 105, 18, 98, 97], ⟨347, true, (249527/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [79, 90, 52, 106, 108, 9], ⟨457, true, (99661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 90, 22, 107, 114, 47, 51], ⟨247, true, (3877/10000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [80, 91, 23, 108, 113, 102, 45], ⟨267, true, (13121/125000)⟩⟩]
def state30 : List Endpoint := [⟨267, true, (13121/125000)⟩, ⟨247, true, (3877/10000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨347, true, (249527/1000000)⟩, ⟨169, true, (72847/500000)⟩, ⟨468, true, (44259/250000)⟩, ⟨689, true, (14537/62500)⟩, ⟨567, true, (6557/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 6, 60, 107, 117, 106, 18], ⟨236, true, (130737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [79, 36, 104, 0, 116, 9, 52], ⟨16, true, (90617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [80, 37, 105, 1, 49, 23, 22], ⟨69, true, (103619/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [80, 101, 36, 2, 52, 105, 15], ⟨456, true, (233673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 102, 37, 3, 57, 17, 99], ⟨469, true, (49369/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [82, 103, 38, 4, 22, 50, 15], ⟨568, true, (14379/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 104, 39, 5, 21, 62, 31], ⟨678, true, (180873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 105, 40, 6, 44, 30, 98], ⟨679, true, (14741/125000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (14741/125000)⟩, ⟨678, true, (180873/1000000)⟩, ⟨568, true, (14379/62500)⟩, ⟨469, true, (49369/125000)⟩, ⟨456, true, (233673/1000000)⟩, ⟨69, true, (103619/500000)⟩, ⟨16, true, (90617/500000)⟩, ⟨236, true, (130737/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨679, true, (14741/125000)⟩, ⟨678, true, (180873/1000000)⟩, ⟨568, true, (14379/62500)⟩, ⟨469, true, (49369/125000)⟩, ⟨456, true, (233673/1000000)⟩, ⟨69, true, (103619/500000)⟩, ⟨16, true, (90617/500000)⟩, ⟨236, true, (130737/1000000)⟩, ⟨267, true, (13121/125000)⟩, ⟨247, true, (3877/10000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨347, true, (249527/1000000)⟩, ⟨169, true, (72847/500000)⟩, ⟨468, true, (44259/250000)⟩, ⟨567, true, (6557/62500)⟩, ⟨13, true, (369889/1000000)⟩, ⟨248, true, (21977/125000)⟩, ⟨489, true, (376599/1000000)⟩, ⟨289, true, (496801/1000000)⟩, ⟨128, true, (82399/200000)⟩, ⟨18, true, (409553/1000000)⟩, ⟨379, true, (15223/125000)⟩, ⟨257, true, (2001/15625)⟩, ⟨56, true, (185409/1000000)⟩, ⟨578, true, (144791/1000000)⟩, ⟨346, true, (168143/1000000)⟩, ⟨369, true, (72727/500000)⟩, ⟨467, true, (44751/250000)⟩, ⟨268, true, (109991/1000000)⟩, ⟨126, true, (158341/1000000)⟩, ⟨168, true, (143663/1000000)⟩, ⟨356, true, (90337/500000)⟩, ⟨478, true, (190599/1000000)⟩, ⟨279, true, (207263/1000000)⟩, ⟨139, true, (40813/200000)⟩, ⟨189, true, (42889/200000)⟩, ⟨129, true, (61339/500000)⟩, ⟨14, true, (173553/500000)⟩, ⟨389, true, (88071/500000)⟩, ⟨138, true, (21381/125000)⟩, ⟨156, true, (91769/250000)⟩, ⟨249, true, (90689/125000)⟩, ⟨247, false, (272633/500000)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 22, 24, 27, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 56, 61, 62, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [54, 73, 29, 7, 18, 38, 35], ⟨689, true, (116661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [43, 28, 9, 80, 42, 34], ⟨269, true, (175017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 5, 0, 81, 83, 77, 40], ⟨368, true, (25463/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 72, 36, 12, 84, 78, 41], ⟨378, true, (64951/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [49, 69, 73, 36, 41, 24, 87], ⟨17, true, (190653/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [50, 70, 74, 37, 21, 57], ⟨247, false, (108891/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 71, 75, 38, 86, 25, 42], ⟨127, true, (48679/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [52, 72, 76, 39, 48, 25], ⟨279, true, (209167/1000000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (209167/1000000)⟩, ⟨127, true, (48679/200000)⟩, ⟨247, false, (108891/200000)⟩, ⟨17, true, (190653/1000000)⟩, ⟨378, true, (64951/500000)⟩, ⟨368, true, (25463/250000)⟩, ⟨269, true, (175017/1000000)⟩, ⟨689, true, (116661/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 73, 77, 40, 84, 47, 42], ⟨137, true, (23899/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 74, 76, 33, 49, 39, 21], ⟨167, true, (176637/1000000)⟩⟩, ⟨.polynomial 60, [18, 10], ⟨249, true, (364873/500000)⟩⟩, ⟨.polynomial 62, [96, 93, 24], ⟨48, true, (90759/250000)⟩⟩, ⟨.polynomial 63, [96, 7, 80], ⟨15, true, (376653/1000000)⟩⟩, ⟨.polynomial 100, [36, 95, 15], ⟨58, true, (508473/1000000)⟩⟩, ⟨.polynomial 64, [20, 96, 44], ⟨18, true, (417897/1000000)⟩⟩, ⟨.polynomial 94, [97, 20, 14], ⟨89, true, (13339/25000)⟩⟩]
def state33 : List Endpoint := [⟨89, true, (13339/25000)⟩, ⟨18, true, (417897/1000000)⟩, ⟨58, true, (508473/1000000)⟩, ⟨15, true, (376653/1000000)⟩, ⟨48, true, (90759/250000)⟩, ⟨249, true, (364873/500000)⟩, ⟨167, true, (176637/1000000)⟩, ⟨137, true, (23899/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [23, 94, 47], ⟨235, true, (404411/1000000)⟩⟩, ⟨.polynomial 66, [24, 46, 90], ⟨123, true, (191039/500000)⟩⟩, ⟨.polynomial 68, [25, 16, 44], ⟨239, true, (56401/125000)⟩⟩, ⟨.polynomial 0, [98, 97, 23], ⟨245, true, (419673/1000000)⟩⟩, ⟨.polynomial 1, [42, 13, 88], ⟨125, true, (464459/1000000)⟩⟩, ⟨.polynomial 69, [99, 49, 23], ⟨258, true, (86611/200000)⟩⟩, ⟨.polynomial 70, [30, 50, 23], ⟨278, true, (49479/125000)⟩⟩, ⟨.polynomial 71, [51, 21, 22], ⟨289, true, (51833/100000)⟩⟩]
def state34 : List Endpoint := [⟨289, true, (51833/100000)⟩, ⟨278, true, (49479/125000)⟩, ⟨258, true, (86611/200000)⟩, ⟨125, true, (464459/1000000)⟩, ⟨245, true, (419673/1000000)⟩, ⟨239, true, (56401/125000)⟩, ⟨123, true, (191039/500000)⟩, ⟨235, true, (404411/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [35, 45, 93], ⟨349, true, (464311/1000000)⟩⟩, ⟨.polynomial 72, [35, 96, 93], ⟨145, true, (285661/1000000)⟩⟩, ⟨.polynomial 73, [94, 40, 16], ⟨156, true, (374549/1000000)⟩⟩, ⟨.polynomial 4, [118, 63, 117, 16, 80], ⟨29, true, (121079/1000000)⟩⟩, ⟨.polynomial 74, [109, 17, 9, 44, 78], ⟨234, true, (84257/500000)⟩⟩, ⟨.polynomial 75, [108, 21, 18, 37, 23], ⟨269, true, (176419/1000000)⟩⟩, ⟨.polynomial 96, [13, 105, 111, 107, 86], ⟨358, true, (5649/50000)⟩⟩, ⟨.polynomial 9, [13, 106, 112, 107, 87], ⟨138, true, (86579/500000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (86579/500000)⟩, ⟨358, true, (5649/50000)⟩, ⟨269, true, (176419/1000000)⟩, ⟨234, true, (84257/500000)⟩, ⟨29, true, (121079/1000000)⟩, ⟨156, true, (374549/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨349, true, (464311/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨138, true, (86579/500000)⟩, ⟨358, true, (5649/50000)⟩, ⟨269, true, (176419/1000000)⟩, ⟨234, true, (84257/500000)⟩, ⟨29, true, (121079/1000000)⟩, ⟨156, true, (374549/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨349, true, (464311/1000000)⟩, ⟨289, true, (51833/100000)⟩, ⟨278, true, (49479/125000)⟩, ⟨258, true, (86611/200000)⟩, ⟨125, true, (464459/1000000)⟩, ⟨245, true, (419673/1000000)⟩, ⟨239, true, (56401/125000)⟩, ⟨89, true, (13339/25000)⟩, ⟨18, true, (417897/1000000)⟩, ⟨58, true, (508473/1000000)⟩, ⟨15, true, (376653/1000000)⟩, ⟨48, true, (90759/250000)⟩, ⟨249, true, (364873/500000)⟩, ⟨137, true, (23899/100000)⟩, ⟨247, false, (108891/200000)⟩, ⟨17, true, (190653/1000000)⟩, ⟨378, true, (64951/500000)⟩, ⟨368, true, (25463/250000)⟩, ⟨689, true, (116661/500000)⟩, ⟨678, true, (180873/1000000)⟩, ⟨568, true, (14379/62500)⟩, ⟨456, true, (233673/1000000)⟩, ⟨69, true, (103619/500000)⟩, ⟨16, true, (90617/500000)⟩, ⟨236, true, (130737/1000000)⟩, ⟨267, true, (13121/125000)⟩, ⟨247, true, (3877/10000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨347, true, (249527/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨13, true, (369889/1000000)⟩, ⟨489, true, (376599/1000000)⟩, ⟨346, true, (168143/1000000)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 49, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 10, [78, 7, 13, 72, 53], ⟨389, true, (179639/1000000)⟩⟩, ⟨.polynomial 78, [4, 39, 20, 73, 47], ⟨248, true, (179777/1000000)⟩⟩, ⟨.polynomial 14, [39, 8, 19, 75, 47], ⟨14, true, (70997/200000)⟩⟩, ⟨.polynomial 16, [7, 70, 83, 22, 60], ⟨129, true, (123533/1000000)⟩⟩, ⟨.polynomial 17, [84, 42, 18, 71, 61], ⟨189, true, (223479/1000000)⟩⟩, ⟨.polynomial 97, [18, 72, 1, 12, 54], ⟨139, true, (209783/1000000)⟩⟩, ⟨.polynomial 18, [25, 68, 14, 72, 48], ⟨279, true, (26697/125000)⟩⟩, ⟨.polynomial 20, [69, 90, 45, 88, 73, 23, 62], ⟨478, true, (191179/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (191179/1000000)⟩, ⟨279, true, (26697/125000)⟩, ⟨139, true, (209783/1000000)⟩, ⟨189, true, (223479/1000000)⟩, ⟨129, true, (123533/1000000)⟩, ⟨14, true, (70997/200000)⟩, ⟨248, true, (179777/1000000)⟩, ⟨389, true, (179639/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 83, [78, 18, 32, 19, 8, 83, 60], ⟨168, true, (5907/40000)⟩⟩, ⟨.polynomial 84, [80, 95, 26, 40, 46, 84, 70], ⟨126, true, (161779/1000000)⟩⟩, ⟨.polynomial 85, [82, 12, 48, 41, 9, 86, 56], ⟨268, true, (14091/125000)⟩⟩, ⟨.polynomial 98, [87, 31, 43, 84, 44, 81, 62], ⟨467, true, (181921/1000000)⟩⟩, ⟨.polynomial 101, [24, 82, 18, 43, 23, 51, 62], ⟨356, true, (91599/500000)⟩⟩, ⟨.polynomial 29, [80, 44, 9, 52, 32, 83, 63], ⟨369, true, (7419/50000)⟩⟩, ⟨.polynomial 87, [12, 0, 52, 45, 33, 38, 61], ⟨346, true, (34399/200000)⟩⟩, ⟨.polynomial 99, [103, 20, 12, 90, 102, 43, 65], ⟨56, true, (94429/500000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (94429/500000)⟩, ⟨346, true, (34399/200000)⟩, ⟨369, true, (7419/50000)⟩, ⟨356, true, (91599/500000)⟩, ⟨467, true, (181921/1000000)⟩, ⟨268, true, (14091/125000)⟩, ⟨126, true, (161779/1000000)⟩, ⟨168, true, (5907/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [104, 80, 35, 97, 20, 50, 73], ⟨257, true, (128677/1000000)⟩⟩, ⟨.polynomial 102, [35, 81, 55, 98, 31, 51, 74], ⟨578, true, (7411/50000)⟩⟩, ⟨.polynomial 34, [95, 80, 85, 27, 14, 10, 67], ⟨178, true, (105417/500000)⟩⟩, ⟨.polynomial 35, [16, 81, 34, 85, 37, 82, 62], ⟨79, true, (1131/6250)⟩⟩, ⟨.polynomial 36, [93, 82, 20, 86, 92, 83, 63], ⟨379, true, (3053/25000)⟩⟩, ⟨.polynomial 89, [105, 103, 6], ⟨34, true, (71599/200000)⟩⟩, ⟨.polynomial 90, [106, 51, 8], ⟨39, true, (224309/500000)⟩⟩, ⟨.polynomial 40, [104, 3, 87], ⟨59, true, (4587/12500)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (4587/12500)⟩, ⟨39, true, (224309/500000)⟩, ⟨34, true, (71599/200000)⟩, ⟨379, true, (3053/25000)⟩, ⟨79, true, (1131/6250)⟩, ⟨178, true, (105417/500000)⟩, ⟨578, true, (7411/50000)⟩, ⟨257, true, (128677/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [54, 103, 15], ⟨18, true, (421909/1000000)⟩⟩, ⟨.polynomial 92, [56, 27, 11], ⟨239, true, (28471/62500)⟩⟩, ⟨.polynomial 93, [101, 15, 53], ⟨258, true, (27237/62500)⟩⟩, ⟨.polynomial 46, [17, 16, 18], ⟨128, true, (211091/500000)⟩⟩, ⟨.polynomial 47, [60, 17, 54], ⟨278, true, (398569/1000000)⟩⟩, ⟨.polynomial 48, [18, 31, 54], ⟨289, true, (522469/1000000)⟩⟩, ⟨.polynomial 49, [65, 9, 96], ⟨349, true, (464647/1000000)⟩⟩, ⟨.polynomial 51, [23, 97, 93], ⟨489, true, (377179/1000000)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (377179/1000000)⟩, ⟨349, true, (464647/1000000)⟩, ⟨289, true, (522469/1000000)⟩, ⟨278, true, (398569/1000000)⟩, ⟨128, true, (211091/500000)⟩, ⟨258, true, (27237/62500)⟩, ⟨239, true, (28471/62500)⟩, ⟨18, true, (421909/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [97, 14, 13], ⟨158, true, (226027/500000)⟩⟩, ⟨.polynomial 57, [50], ⟨13, true, (376653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 104, 64, 118, 48, 33, 29], ⟨689, true, (24037/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [94, 21, 64, 119, 53, 107, 3], ⟨468, true, (35781/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [94, 0, 115, 118, 116, 103, 31], ⟨169, true, (73621/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [93, 102, 59, 118, 15, 111, 110], ⟨347, true, (50023/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [93, 102, 18, 119, 126, 50, 57], ⟨247, true, (389613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [94, 103, 19, 120, 125, 114, 41], ⟨267, true, (13217/125000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (13217/125000)⟩, ⟨247, true, (389613/1000000)⟩, ⟨347, true, (50023/200000)⟩, ⟨169, true, (73621/500000)⟩, ⟨468, true, (35781/200000)⟩, ⟨689, true, (24037/100000)⟩, ⟨13, true, (376653/1000000)⟩, ⟨158, true, (226027/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [94, 5, 69, 119, 129, 118, 14], ⟨236, true, (131863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [93, 28, 116, 0, 128, 7, 58], ⟨16, true, (36769/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [94, 29, 117, 1, 46, 19, 18], ⟨69, true, (210643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [94, 113, 33, 2, 55, 117, 49], ⟨456, true, (234033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [95, 114, 34, 3, 63, 13, 111], ⟨469, true, (49641/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [96, 115, 35, 4, 18, 46, 12], ⟨568, true, (29459/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [97, 116, 36, 5, 17, 69, 27], ⟨678, true, (188443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [98, 117, 37, 6, 40, 26, 110], ⟨679, true, (14893/125000)⟩⟩]
def state41 : List Endpoint := [⟨679, true, (14893/125000)⟩, ⟨678, true, (188443/1000000)⟩, ⟨568, true, (29459/125000)⟩, ⟨469, true, (49641/125000)⟩, ⟨456, true, (234033/1000000)⟩, ⟨69, true, (210643/1000000)⟩, ⟨16, true, (36769/200000)⟩, ⟨236, true, (131863/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨679, true, (14893/125000)⟩, ⟨678, true, (188443/1000000)⟩, ⟨568, true, (29459/125000)⟩, ⟨469, true, (49641/125000)⟩, ⟨456, true, (234033/1000000)⟩, ⟨69, true, (210643/1000000)⟩, ⟨16, true, (36769/200000)⟩, ⟨236, true, (131863/1000000)⟩, ⟨267, true, (13217/125000)⟩, ⟨247, true, (389613/1000000)⟩, ⟨347, true, (50023/200000)⟩, ⟨169, true, (73621/500000)⟩, ⟨468, true, (35781/200000)⟩, ⟨13, true, (376653/1000000)⟩, ⟨489, true, (377179/1000000)⟩, ⟨289, true, (522469/1000000)⟩, ⟨128, true, (211091/500000)⟩, ⟨18, true, (421909/1000000)⟩, ⟨34, true, (71599/200000)⟩, ⟨379, true, (3053/25000)⟩, ⟨578, true, (7411/50000)⟩, ⟨257, true, (128677/1000000)⟩, ⟨56, true, (94429/500000)⟩, ⟨346, true, (34399/200000)⟩, ⟨369, true, (7419/50000)⟩, ⟨356, true, (91599/500000)⟩, ⟨467, true, (181921/1000000)⟩, ⟨268, true, (14091/125000)⟩, ⟨126, true, (161779/1000000)⟩, ⟨168, true, (5907/40000)⟩, ⟨478, true, (191179/1000000)⟩, ⟨279, true, (26697/125000)⟩, ⟨139, true, (209783/1000000)⟩, ⟨189, true, (223479/1000000)⟩, ⟨129, true, (123533/1000000)⟩, ⟨14, true, (70997/200000)⟩, ⟨248, true, (179777/1000000)⟩, ⟨389, true, (179639/1000000)⟩, ⟨138, true, (86579/500000)⟩, ⟨29, true, (121079/1000000)⟩, ⟨156, true, (374549/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨249, true, (364873/500000)⟩, ⟨247, false, (108891/200000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 23, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 53, 54, 67, 69, 82, 84, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [57, 76, 28, 7, 15, 37, 33], ⟨689, true, (241473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [44, 27, 9, 83, 43, 32], ⟨269, true, (89101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 5, 0, 84, 86, 80, 39], ⟨368, true, (6389/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 75, 34, 12, 87, 81, 40], ⟨378, true, (32911/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 75, 78, 48, 22, 95, 17], ⟨37, true, (398283/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [53, 73, 77, 35, 99, 51, 44], ⟨27, true, (149803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [54, 74, 78, 36, 41, 23, 92], ⟨17, true, (48529/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [55, 75, 79, 37, 43, 62], ⟨247, false, (543777/1000000)⟩⟩]
def state42 : List Endpoint := [⟨247, false, (543777/1000000)⟩, ⟨17, true, (48529/250000)⟩, ⟨27, true, (149803/1000000)⟩, ⟨37, true, (398283/1000000)⟩, ⟨378, true, (32911/250000)⟩, ⟨368, true, (6389/62500)⟩, ⟨269, true, (89101/500000)⟩, ⟨689, true, (241473/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [56, 76, 80, 38, 91, 24, 42], ⟨127, true, (245701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [57, 77, 81, 39, 51, 24], ⟨279, true, (53571/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [58, 78, 82, 40, 89, 48, 42], ⟨137, true, (242043/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 79, 81, 31, 51, 40, 22], ⟨167, true, (90193/500000)⟩⟩, ⟨.polynomial 60, [20, 12], ⟨249, true, (73173/100000)⟩⟩, ⟨.polynomial 62, [101, 98, 25], ⟨48, true, (72981/200000)⟩⟩, ⟨.polynomial 63, [101, 7, 85], ⟨15, true, (95029/250000)⟩⟩, ⟨.polynomial 100, [37, 100, 17], ⟨58, true, (51753/100000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (51753/100000)⟩, ⟨15, true, (95029/250000)⟩, ⟨48, true, (72981/200000)⟩, ⟨249, true, (73173/100000)⟩, ⟨167, true, (90193/500000)⟩, ⟨137, true, (242043/1000000)⟩, ⟨279, true, (53571/250000)⟩, ⟨127, true, (245701/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 64, [22, 101, 45], ⟨18, true, (10613/25000)⟩⟩, ⟨.polynomial 94, [102, 22, 16], ⟨89, true, (136279/250000)⟩⟩, ⟨.polynomial 95, [25, 99, 43], ⟨235, true, (408061/1000000)⟩⟩, ⟨.polynomial 66, [26, 47, 95], ⟨123, true, (193321/500000)⟩⟩, ⟨.polynomial 68, [27, 18, 44], ⟨239, true, (91689/200000)⟩⟩, ⟨.polynomial 0, [103, 102, 25], ⟨245, true, (420033/1000000)⟩⟩, ⟨.polynomial 1, [43, 13, 93], ⟨125, true, (233689/500000)⟩⟩, ⟨.polynomial 69, [104, 50, 25], ⟨258, true, (2207/5000)⟩⟩]
def state44 : List Endpoint := [⟨258, true, (2207/5000)⟩, ⟨125, true, (233689/500000)⟩, ⟨245, true, (420033/1000000)⟩, ⟨239, true, (91689/200000)⟩, ⟨123, true, (193321/500000)⟩, ⟨235, true, (408061/1000000)⟩, ⟨89, true, (136279/250000)⟩, ⟨18, true, (10613/25000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 70, [32, 51, 25], ⟨278, true, (406907/1000000)⟩⟩, ⟨.polynomial 71, [52, 23, 24], ⟨289, true, (532403/1000000)⟩⟩, ⟨.polynomial 2, [36, 45, 98], ⟨349, true, (93047/200000)⟩⟩, ⟨.polynomial 73, [98, 72, 15], ⟨156, true, (189149/500000)⟩⟩, ⟨.polynomial 4, [122, 62, 121, 15, 84], ⟨29, true, (121581/1000000)⟩⟩, ⟨.polynomial 74, [113, 16, 8, 65, 82], ⟨234, true, (8613/50000)⟩⟩, ⟨.polynomial 75, [112, 20, 17, 38, 22], ⟨269, true, (178931/1000000)⟩⟩, ⟨.polynomial 96, [12, 109, 115, 111, 90], ⟨358, true, (3553/31250)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (3553/31250)⟩, ⟨269, true, (178931/1000000)⟩, ⟨234, true, (8613/50000)⟩, ⟨29, true, (121581/1000000)⟩, ⟨156, true, (189149/500000)⟩, ⟨349, true, (93047/200000)⟩, ⟨289, true, (532403/1000000)⟩, ⟨278, true, (406907/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨358, true, (3553/31250)⟩, ⟨269, true, (178931/1000000)⟩, ⟨234, true, (8613/50000)⟩, ⟨29, true, (121581/1000000)⟩, ⟨156, true, (189149/500000)⟩, ⟨349, true, (93047/200000)⟩, ⟨289, true, (532403/1000000)⟩, ⟨278, true, (406907/1000000)⟩, ⟨258, true, (2207/5000)⟩, ⟨125, true, (233689/500000)⟩, ⟨245, true, (420033/1000000)⟩, ⟨239, true, (91689/200000)⟩, ⟨123, true, (193321/500000)⟩, ⟨89, true, (136279/250000)⟩, ⟨18, true, (10613/25000)⟩, ⟨58, true, (51753/100000)⟩, ⟨15, true, (95029/250000)⟩, ⟨48, true, (72981/200000)⟩, ⟨249, true, (73173/100000)⟩, ⟨137, true, (242043/1000000)⟩, ⟨247, false, (543777/1000000)⟩, ⟨17, true, (48529/250000)⟩, ⟨27, true, (149803/1000000)⟩, ⟨37, true, (398283/1000000)⟩, ⟨378, true, (32911/250000)⟩, ⟨368, true, (6389/62500)⟩, ⟨689, true, (241473/1000000)⟩, ⟨678, true, (188443/1000000)⟩, ⟨568, true, (29459/125000)⟩, ⟨456, true, (234033/1000000)⟩, ⟨69, true, (210643/1000000)⟩, ⟨16, true, (36769/200000)⟩, ⟨236, true, (131863/1000000)⟩, ⟨267, true, (13217/125000)⟩, ⟨247, true, (389613/1000000)⟩, ⟨347, true, (50023/200000)⟩, ⟨13, true, (376653/1000000)⟩, ⟨489, true, (377179/1000000)⟩, ⟨346, true, (34399/200000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 45, 46, 55, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [12, 74, 80, 75, 55], ⟨138, true, (87027/500000)⟩⟩, ⟨.polynomial 10, [81, 6, 12, 75, 56], ⟨389, true, (4531/25000)⟩⟩, ⟨.polynomial 78, [4, 39, 20, 76, 50], ⟨248, true, (182097/1000000)⟩⟩, ⟨.polynomial 14, [39, 42, 19, 78, 50], ⟨14, true, (22463/62500)⟩⟩, ⟨.polynomial 16, [7, 73, 86, 22, 63], ⟨129, true, (123927/1000000)⟩⟩, ⟨.polynomial 17, [87, 42, 18, 74, 64], ⟨189, true, (227463/1000000)⟩⟩, ⟨.polynomial 97, [17, 75, 1, 11, 57], ⟨139, true, (42487/200000)⟩⟩, ⟨.polynomial 18, [25, 71, 13, 75, 51], ⟨279, true, (54081/250000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (54081/250000)⟩, ⟨139, true, (42487/200000)⟩, ⟨189, true, (227463/1000000)⟩, ⟨129, true, (123927/1000000)⟩, ⟨14, true, (22463/62500)⟩, ⟨248, true, (182097/1000000)⟩, ⟨389, true, (4531/25000)⟩, ⟨138, true, (87027/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 20, [72, 93, 45, 91, 76, 23, 65], ⟨478, true, (192651/1000000)⟩⟩, ⟨.polynomial 83, [81, 17, 34, 18, 8, 86, 63], ⟨168, true, (14957/100000)⟩⟩, ⟨.polynomial 84, [83, 98, 26, 42, 46, 87, 73], ⟨126, true, (163601/1000000)⟩⟩, ⟨.polynomial 85, [85, 12, 48, 43, 9, 89, 59], ⟨268, true, (113937/1000000)⟩⟩, ⟨.polynomial 98, [90, 31, 45, 87, 46, 84, 65], ⟨467, true, (18331/100000)⟩⟩, ⟨.polynomial 101, [23, 85, 52, 45, 22, 51, 65], ⟨356, true, (5823/31250)⟩⟩, ⟨.polynomial 29, [83, 46, 9, 52, 32, 86, 66], ⟨369, true, (9351/62500)⟩⟩, ⟨.polynomial 87, [12, 0, 52, 47, 33, 40, 64], ⟨346, true, (173763/1000000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (173763/1000000)⟩, ⟨369, true, (9351/62500)⟩, ⟨356, true, (5823/31250)⟩, ⟨467, true, (18331/100000)⟩, ⟨268, true, (113937/1000000)⟩, ⟨126, true, (163601/1000000)⟩, ⟨168, true, (14957/100000)⟩, ⟨478, true, (192651/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 99, [106, 20, 12, 93, 105, 45, 68], ⟨56, true, (95313/500000)⟩⟩, ⟨.polynomial 32, [107, 83, 35, 100, 20, 57, 76], ⟨257, true, (64481/500000)⟩⟩, ⟨.polynomial 102, [35, 84, 55, 101, 31, 58, 77], ⟨578, true, (149897/1000000)⟩⟩, ⟨.polynomial 34, [98, 83, 88, 26, 14, 10, 70], ⟨178, true, (107333/500000)⟩⟩, ⟨.polynomial 35, [16, 84, 34, 88, 37, 85, 65], ⟨79, true, (183017/1000000)⟩⟩, ⟨.polynomial 36, [96, 85, 20, 89, 95, 86, 66], ⟨379, true, (122263/1000000)⟩⟩, ⟨.polynomial 89, [108, 106, 6], ⟨34, true, (359763/1000000)⟩⟩, ⟨.polynomial 90, [109, 53, 8], ⟨39, true, (453259/1000000)⟩⟩]
def state48 : List Endpoint := [⟨39, true, (453259/1000000)⟩, ⟨34, true, (359763/1000000)⟩, ⟨379, true, (122263/1000000)⟩, ⟨79, true, (183017/1000000)⟩, ⟨178, true, (107333/500000)⟩, ⟨578, true, (149897/1000000)⟩, ⟨257, true, (64481/500000)⟩, ⟨56, true, (95313/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 40, [107, 3, 90], ⟨59, true, (369017/1000000)⟩⟩, ⟨.polynomial 41, [56, 106, 15], ⟨18, true, (85283/200000)⟩⟩, ⟨.polynomial 92, [58, 27, 11], ⟨239, true, (46041/100000)⟩⟩, ⟨.polynomial 93, [104, 15, 55], ⟨258, true, (442609/1000000)⟩⟩, ⟨.polynomial 46, [17, 16, 18], ⟨128, true, (106777/250000)⟩⟩, ⟨.polynomial 47, [62, 17, 56], ⟨278, true, (102029/250000)⟩⟩, ⟨.polynomial 48, [18, 31, 56], ⟨289, true, (534341/1000000)⟩⟩, ⟨.polynomial 49, [66, 9, 99], ⟨349, true, (232689/500000)⟩⟩]
def state49 : List Endpoint := [⟨349, true, (232689/500000)⟩, ⟨289, true, (534341/1000000)⟩, ⟨278, true, (102029/250000)⟩, ⟨128, true, (106777/250000)⟩, ⟨258, true, (442609/1000000)⟩, ⟨239, true, (46041/100000)⟩, ⟨18, true, (85283/200000)⟩, ⟨59, true, (369017/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 51, [23, 100, 96], ⟨489, true, (378651/1000000)⟩⟩, ⟨.polynomial 52, [100, 14, 13], ⟨158, true, (457563/1000000)⟩⟩, ⟨.polynomial 57, [50], ⟨13, true, (95029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [97, 107, 66, 121, 48, 33, 29], ⟨689, true, (48771/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [97, 21, 66, 122, 53, 110, 3], ⟨468, true, (89937/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [97, 0, 118, 121, 119, 106, 31], ⟨169, true, (5917/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [96, 105, 59, 121, 15, 114, 113], ⟨347, true, (50077/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [96, 105, 18, 122, 129, 49, 57], ⟨247, true, (390499/1000000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (390499/1000000)⟩, ⟨347, true, (50077/200000)⟩, ⟨169, true, (5917/40000)⟩, ⟨468, true, (89937/500000)⟩, ⟨689, true, (48771/200000)⟩, ⟨13, true, (95029/250000)⟩, ⟨158, true, (457563/1000000)⟩, ⟨489, true, (378651/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [97, 106, 19, 123, 128, 117, 41], ⟨267, true, (2653/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [97, 5, 71, 122, 132, 121, 14], ⟨236, true, (66193/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [96, 28, 119, 0, 131, 7, 58], ⟨16, true, (11573/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [97, 29, 120, 1, 65, 66, 126], ⟨67, true, (4641/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [98, 30, 121, 2, 47, 20, 19], ⟨69, true, (212169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [98, 117, 34, 3, 55, 121, 84], ⟨456, true, (234187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [99, 118, 35, 4, 64, 14, 115], ⟨469, true, (398183/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [100, 119, 36, 5, 19, 47, 13], ⟨568, true, (59663/250000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (59663/250000)⟩, ⟨469, true, (398183/1000000)⟩, ⟨456, true, (234187/1000000)⟩, ⟨69, true, (212169/1000000)⟩, ⟨67, true, (4641/31250)⟩, ⟨16, true, (11573/62500)⟩, ⟨236, true, (66193/500000)⟩, ⟨267, true, (2653/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨568, true, (59663/250000)⟩, ⟨469, true, (398183/1000000)⟩, ⟨456, true, (234187/1000000)⟩, ⟨69, true, (212169/1000000)⟩, ⟨67, true, (4641/31250)⟩, ⟨16, true, (11573/62500)⟩, ⟨236, true, (66193/500000)⟩, ⟨267, true, (2653/25000)⟩, ⟨247, true, (390499/1000000)⟩, ⟨347, true, (50077/200000)⟩, ⟨169, true, (5917/40000)⟩, ⟨468, true, (89937/500000)⟩, ⟨13, true, (95029/250000)⟩, ⟨158, true, (457563/1000000)⟩, ⟨489, true, (378651/1000000)⟩, ⟨289, true, (534341/1000000)⟩, ⟨278, true, (102029/250000)⟩, ⟨128, true, (106777/250000)⟩, ⟨18, true, (85283/200000)⟩, ⟨34, true, (359763/1000000)⟩, ⟨379, true, (122263/1000000)⟩, ⟨178, true, (107333/500000)⟩, ⟨578, true, (149897/1000000)⟩, ⟨257, true, (64481/500000)⟩, ⟨56, true, (95313/500000)⟩, ⟨346, true, (173763/1000000)⟩, ⟨369, true, (9351/62500)⟩, ⟨356, true, (5823/31250)⟩, ⟨467, true, (18331/100000)⟩, ⟨268, true, (113937/1000000)⟩, ⟨126, true, (163601/1000000)⟩, ⟨168, true, (14957/100000)⟩, ⟨478, true, (192651/1000000)⟩, ⟨279, true, (54081/250000)⟩, ⟨139, true, (42487/200000)⟩, ⟨189, true, (227463/1000000)⟩, ⟨129, true, (123927/1000000)⟩, ⟨14, true, (22463/62500)⟩, ⟨248, true, (182097/1000000)⟩, ⟨389, true, (4531/25000)⟩, ⟨138, true, (87027/500000)⟩, ⟨29, true, (121581/1000000)⟩, ⟨156, true, (189149/500000)⟩, ⟨249, true, (73173/100000)⟩, ⟨247, false, (543777/1000000)⟩, ⟨378, true, (32911/250000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 52, 66, 68, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 79, 30, 6, 16, 45, 21], ⟨678, true, (1919/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 80, 31, 7, 34, 21, 73], ⟨679, true, (119689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 81, 32, 8, 17, 41, 37], ⟨689, true, (122599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [47, 31, 10, 88, 46, 36], ⟨269, true, (44949/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [62, 5, 0, 89, 91, 85, 43], ⟨368, true, (51197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 80, 38, 13, 92, 86, 44], ⟨378, true, (4139/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 80, 83, 53, 25, 100, 18], ⟨37, true, (20003/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [58, 78, 82, 39, 104, 56, 48], ⟨27, true, (150133/1000000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (150133/1000000)⟩, ⟨37, true, (20003/50000)⟩, ⟨378, true, (4139/31250)⟩, ⟨368, true, (51197/500000)⟩, ⟨269, true, (44949/250000)⟩, ⟨689, true, (122599/500000)⟩, ⟨679, true, (119689/1000000)⟩, ⟨678, true, (1919/10000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [59, 79, 83, 40, 45, 26, 97], ⟨17, true, (48911/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [60, 80, 84, 41, 47, 67], ⟨247, false, (27169/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 81, 85, 42, 96, 27, 46], ⟨127, true, (246803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [62, 82, 86, 43, 54, 26], ⟨279, true, (43331/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [63, 83, 87, 44, 94, 52, 46], ⟨137, true, (243507/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 84, 86, 35, 55, 44, 23], ⟨167, true, (181691/1000000)⟩⟩, ⟨.polynomial 60, [21, 12], ⟨249, true, (732659/1000000)⟩⟩, ⟨.polynomial 62, [106, 103, 26], ⟨48, true, (182937/500000)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (182937/500000)⟩, ⟨249, true, (732659/1000000)⟩, ⟨167, true, (181691/1000000)⟩, ⟨137, true, (243507/1000000)⟩, ⟨279, true, (43331/200000)⟩, ⟨127, true, (246803/1000000)⟩, ⟨247, false, (27169/50000)⟩, ⟨17, true, (48911/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [106, 7, 90], ⟨15, true, (95411/250000)⟩⟩, ⟨.polynomial 100, [41, 105, 17], ⟨58, true, (261139/500000)⟩⟩, ⟨.polynomial 64, [23, 106, 49], ⟨18, true, (213869/500000)⟩⟩, ⟨.polynomial 65, [23, 107, 18], ⟨78, true, (108353/250000)⟩⟩, ⟨.polynomial 94, [108, 23, 17], ⟨89, true, (550367/1000000)⟩⟩, ⟨.polynomial 95, [27, 105, 48], ⟨235, true, (205861/500000)⟩⟩, ⟨.polynomial 66, [28, 52, 101], ⟨123, true, (388987/1000000)⟩⟩, ⟨.polynomial 68, [29, 19, 49], ⟨239, true, (230899/500000)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (230899/500000)⟩, ⟨123, true, (388987/1000000)⟩, ⟨235, true, (205861/500000)⟩, ⟨89, true, (550367/1000000)⟩, ⟨78, true, (108353/250000)⟩, ⟨18, true, (213869/500000)⟩, ⟨58, true, (261139/500000)⟩, ⟨15, true, (95411/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 0, [109, 108, 26], ⟨245, true, (420187/1000000)⟩⟩, ⟨.polynomial 1, [48, 14, 99], ⟨125, true, (93753/200000)⟩⟩, ⟨.polynomial 69, [110, 55, 26], ⟨258, true, (445589/1000000)⟩⟩, ⟨.polynomial 70, [34, 56, 26], ⟨278, true, (411957/1000000)⟩⟩, ⟨.polynomial 71, [57, 24, 25], ⟨289, true, (538931/1000000)⟩⟩, ⟨.polynomial 2, [38, 49, 104], ⟨349, true, (29103/62500)⟩⟩, ⟨.polynomial 73, [104, 78, 16], ⟨156, true, (379603/1000000)⟩⟩, ⟨.polynomial 4, [128, 67, 127, 16, 90], ⟨29, true, (60907/500000)⟩⟩]
def state55 : List Endpoint := [⟨29, true, (60907/500000)⟩, ⟨156, true, (379603/1000000)⟩, ⟨349, true, (29103/62500)⟩, ⟨289, true, (538931/1000000)⟩, ⟨278, true, (411957/1000000)⟩, ⟨258, true, (445589/1000000)⟩, ⟨125, true, (93753/200000)⟩, ⟨245, true, (420187/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨29, true, (60907/500000)⟩, ⟨156, true, (379603/1000000)⟩, ⟨349, true, (29103/62500)⟩, ⟨289, true, (538931/1000000)⟩, ⟨278, true, (411957/1000000)⟩, ⟨258, true, (445589/1000000)⟩, ⟨125, true, (93753/200000)⟩, ⟨245, true, (420187/1000000)⟩, ⟨239, true, (230899/500000)⟩, ⟨123, true, (388987/1000000)⟩, ⟨235, true, (205861/500000)⟩, ⟨89, true, (550367/1000000)⟩, ⟨78, true, (108353/250000)⟩, ⟨18, true, (213869/500000)⟩, ⟨58, true, (261139/500000)⟩, ⟨15, true, (95411/250000)⟩, ⟨48, true, (182937/500000)⟩, ⟨249, true, (732659/1000000)⟩, ⟨137, true, (243507/1000000)⟩, ⟨279, true, (43331/200000)⟩, ⟨247, false, (27169/50000)⟩, ⟨17, true, (48911/250000)⟩, ⟨27, true, (150133/1000000)⟩, ⟨37, true, (20003/50000)⟩, ⟨378, true, (4139/31250)⟩, ⟨368, true, (51197/500000)⟩, ⟨689, true, (122599/500000)⟩, ⟨678, true, (1919/10000)⟩, ⟨568, true, (59663/250000)⟩, ⟨456, true, (234187/1000000)⟩, ⟨69, true, (212169/1000000)⟩, ⟨16, true, (11573/62500)⟩, ⟨236, true, (66193/500000)⟩, ⟨267, true, (2653/25000)⟩, ⟨247, true, (390499/1000000)⟩, ⟨347, true, (50077/200000)⟩, ⟨13, true, (95029/250000)⟩, ⟨158, true, (457563/1000000)⟩, ⟨489, true, (378651/1000000)⟩, ⟨346, true, (173763/1000000)⟩, ⟨248, true, (182097/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨13, false, (76137611697/125000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 35, 37, 38, 39, 40, 41, 44, 45, 46, 57, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [82, 17, 8, 40, 51], ⟨234, true, (43569/250000)⟩⟩, ⟨.polynomial 75, [81, 20, 18, 34, 21], ⟨269, true, (90083/500000)⟩⟩, ⟨.polynomial 96, [12, 78, 84, 80, 59], ⟨358, true, (57207/500000)⟩⟩, ⟨.polynomial 9, [12, 79, 85, 80, 60], ⟨138, true, (87257/500000)⟩⟩, ⟨.polynomial 10, [86, 6, 12, 80, 61], ⟨389, true, (181979/1000000)⟩⟩, ⟨.polynomial 78, [4, 43, 22, 81, 55], ⟨248, true, (22951/125000)⟩⟩, ⟨.polynomial 14, [42, 47, 21, 83, 55], ⟨14, true, (90381/250000)⟩⟩, ⟨.polynomial 16, [7, 78, 91, 24, 68], ⟨129, true, (124111/1000000)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (124111/1000000)⟩, ⟨14, true, (90381/250000)⟩, ⟨248, true, (22951/125000)⟩, ⟨389, true, (181979/1000000)⟩, ⟨138, true, (87257/500000)⟩, ⟨358, true, (57207/500000)⟩, ⟨269, true, (90083/500000)⟩, ⟨234, true, (43569/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 17, [92, 46, 19, 79, 69], ⟨189, true, (22941/100000)⟩⟩, ⟨.polynomial 97, [17, 80, 1, 11, 62], ⟨139, true, (213663/1000000)⟩⟩, ⟨.polynomial 18, [27, 76, 13, 80, 56], ⟨279, true, (136/625)⟩⟩, ⟨.polynomial 20, [77, 98, 49, 96, 81, 25, 70], ⟨478, true, (193601/1000000)⟩⟩, ⟨.polynomial 83, [86, 17, 37, 18, 8, 91, 68], ⟨168, true, (150501/1000000)⟩⟩, ⟨.polynomial 84, [88, 103, 28, 45, 49, 92, 78], ⟨126, true, (164473/1000000)⟩⟩, ⟨.polynomial 85, [90, 12, 52, 46, 9, 94, 64], ⟨268, true, (4589/40000)⟩⟩, ⟨.polynomial 98, [95, 33, 48, 92, 49, 89, 70], ⟨467, true, (11499/62500)⟩⟩]
def state57 : List Endpoint := [⟨467, true, (11499/62500)⟩, ⟨268, true, (4589/40000)⟩, ⟨126, true, (164473/1000000)⟩, ⟨168, true, (150501/1000000)⟩, ⟨478, true, (193601/1000000)⟩, ⟨279, true, (136/625)⟩, ⟨139, true, (213663/1000000)⟩, ⟨189, true, (22941/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 29, [87, 48, 8, 55, 33, 90, 70], ⟨369, true, (150189/1000000)⟩⟩, ⟨.polynomial 87, [11, 0, 55, 49, 34, 42, 68], ⟨346, true, (87421/500000)⟩⟩, ⟨.polynomial 103, [24, 43, 55, 50, 23, 92, 70], ⟨356, true, (187873/1000000)⟩⟩, ⟨.polynomial 88, [104, 57, 31, 92, 33, 89, 80], ⟨578, true, (37703/250000)⟩⟩, ⟨.polynomial 99, [112, 21, 13, 99, 111, 49, 74], ⟨56, true, (191309/1000000)⟩⟩, ⟨.polynomial 32, [113, 89, 38, 106, 21, 63, 82], ⟨257, true, (25819/200000)⟩⟩, ⟨.polynomial 34, [103, 88, 93, 26, 14, 10, 75], ⟨178, true, (43291/200000)⟩⟩, ⟨.polynomial 35, [16, 89, 36, 93, 39, 90, 70], ⟨79, true, (184021/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (184021/1000000)⟩, ⟨178, true, (43291/200000)⟩, ⟨257, true, (25819/200000)⟩, ⟨56, true, (191309/1000000)⟩, ⟨578, true, (37703/250000)⟩, ⟨356, true, (187873/1000000)⟩, ⟨346, true, (87421/500000)⟩, ⟨369, true, (150189/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 36, [101, 90, 20, 94, 100, 91, 71], ⟨379, true, (3823/31250)⟩⟩, ⟨.polynomial 89, [113, 111, 7], ⟨34, true, (180421/500000)⟩⟩, ⟨.polynomial 90, [114, 56, 9], ⟨39, true, (227679/500000)⟩⟩, ⟨.polynomial 40, [112, 3, 95], ⟨59, true, (370021/1000000)⟩⟩, ⟨.polynomial 41, [59, 111, 15], ⟨18, true, (428669/1000000)⟩⟩, ⟨.polynomial 92, [61, 27, 12], ⟨239, true, (462741/1000000)⟩⟩, ⟨.polynomial 93, [109, 15, 58], ⟨258, true, (446377/1000000)⟩⟩, ⟨.polynomial 46, [17, 16, 18], ⟨128, true, (429699/1000000)⟩⟩]
def state59 : List Endpoint := [⟨128, true, (429699/1000000)⟩, ⟨258, true, (446377/1000000)⟩, ⟨239, true, (462741/1000000)⟩, ⟨18, true, (428669/1000000)⟩, ⟨59, true, (370021/1000000)⟩, ⟨39, true, (227679/500000)⟩, ⟨34, true, (180421/500000)⟩, ⟨379, true, (3823/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [65, 17, 59], ⟨278, true, (82549/200000)⟩⟩, ⟨.polynomial 48, [18, 31, 59], ⟨289, true, (540089/1000000)⟩⟩, ⟨.polynomial 49, [69, 9, 104], ⟨349, true, (465721/1000000)⟩⟩, ⟨.polynomial 51, [23, 105, 101], ⟨489, true, (379601/1000000)⟩⟩, ⟨.polynomial 52, [105, 16, 13], ⟨158, true, (460267/1000000)⟩⟩, ⟨.polynomial 57, [52], ⟨13, true, (95411/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 112, 69, 126, 49, 33, 29], ⟨689, true, (245467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [102, 22, 69, 127, 55, 115, 3], ⟨468, true, (90189/500000)⟩⟩]
def state60 : List Endpoint := [⟨468, true, (90189/500000)⟩, ⟨689, true, (245467/1000000)⟩, ⟨13, true, (95411/250000)⟩, ⟨158, true, (460267/1000000)⟩, ⟨489, true, (379601/1000000)⟩, ⟨349, true, (465721/1000000)⟩, ⟨289, true, (540089/1000000)⟩, ⟨278, true, (82549/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨468, true, (90189/500000)⟩, ⟨689, true, (245467/1000000)⟩, ⟨13, true, (95411/250000)⟩, ⟨158, true, (460267/1000000)⟩, ⟨489, true, (379601/1000000)⟩, ⟨349, true, (465721/1000000)⟩, ⟨289, true, (540089/1000000)⟩, ⟨278, true, (82549/200000)⟩, ⟨128, true, (429699/1000000)⟩, ⟨258, true, (446377/1000000)⟩, ⟨239, true, (462741/1000000)⟩, ⟨18, true, (428669/1000000)⟩, ⟨59, true, (370021/1000000)⟩, ⟨39, true, (227679/500000)⟩, ⟨34, true, (180421/500000)⟩, ⟨379, true, (3823/31250)⟩, ⟨79, true, (184021/1000000)⟩, ⟨178, true, (43291/200000)⟩, ⟨257, true, (25819/200000)⟩, ⟨56, true, (191309/1000000)⟩, ⟨578, true, (37703/250000)⟩, ⟨356, true, (187873/1000000)⟩, ⟨346, true, (87421/500000)⟩, ⟨369, true, (150189/1000000)⟩, ⟨467, true, (11499/62500)⟩, ⟨268, true, (4589/40000)⟩, ⟨126, true, (164473/1000000)⟩, ⟨168, true, (150501/1000000)⟩, ⟨478, true, (193601/1000000)⟩, ⟨279, true, (136/625)⟩, ⟨139, true, (213663/1000000)⟩, ⟨189, true, (22941/100000)⟩, ⟨129, true, (124111/1000000)⟩, ⟨14, true, (90381/250000)⟩, ⟨248, true, (22951/125000)⟩, ⟨389, true, (181979/1000000)⟩, ⟨138, true, (87257/500000)⟩, ⟨358, true, (57207/500000)⟩, ⟨269, true, (90083/500000)⟩, ⟨29, true, (60907/500000)⟩, ⟨156, true, (379603/1000000)⟩, ⟨245, true, (420187/1000000)⟩, ⟨15, true, (95411/250000)⟩, ⟨249, true, (732659/1000000)⟩, ⟨247, false, (27169/50000)⟩, ⟨17, true, (48911/250000)⟩, ⟨27, true, (150133/1000000)⟩, ⟨37, true, (20003/50000)⟩, ⟨378, true, (4139/31250)⟩, ⟨69, true, (212169/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 47, 55, 57, 60, 61, 62, 63, 64, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [71, 0, 91, 94, 92, 79, 31], ⟨169, true, (148259/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 78, 46, 94, 15, 87, 86], ⟨347, true, (5011/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 78, 18, 95, 102, 43, 45], ⟨247, true, (9773/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [71, 79, 19, 96, 101, 90, 41], ⟨267, true, (26577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 5, 53, 95, 105, 94, 14], ⟨236, true, (33159/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [70, 26, 92, 0, 104, 7, 47], ⟨16, true, (185761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [71, 27, 93, 1, 52, 53, 99], ⟨67, true, (931/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [72, 28, 94, 2, 46, 20, 19], ⟨69, true, (212883/1000000)⟩⟩]
def state61 : List Endpoint := [⟨69, true, (212883/1000000)⟩, ⟨67, true, (931/6250)⟩, ⟨16, true, (185761/1000000)⟩, ⟨236, true, (33159/250000)⟩, ⟨267, true, (26577/250000)⟩, ⟨247, true, (9773/25000)⟩, ⟨347, true, (5011/20000)⟩, ⟨169, true, (148259/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 90, 34, 3, 49, 94, 58], ⟨456, true, (234257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 91, 35, 4, 52, 14, 88], ⟨469, true, (99671/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [74, 92, 36, 5, 19, 47, 13], ⟨568, true, (24041/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [75, 93, 37, 6, 18, 59, 28], ⟨678, true, (193537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 94, 38, 7, 41, 27, 87], ⟨679, true, (23989/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 95, 39, 8, 19, 48, 44], ⟨689, true, (30873/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [58, 38, 10, 102, 57, 43], ⟨269, true, (180581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [59, 39, 11, 103, 75, 19, 89], ⟨689, false, (462919/1000000)⟩⟩]
def state62 : List Endpoint := [⟨689, false, (462919/1000000)⟩, ⟨269, true, (180581/1000000)⟩, ⟨689, true, (30873/125000)⟩, ⟨679, true, (23989/200000)⟩, ⟨678, true, (193537/1000000)⟩, ⟨568, true, (24041/100000)⟩, ⟨469, true, (99671/250000)⟩, ⟨456, true, (234257/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 6, 1, 104, 106, 100, 51], ⟨368, true, (102473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 95, 46, 14, 107, 101, 52], ⟨378, true, (132821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 95, 98, 69, 32, 115, 20], ⟨37, true, (100257/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [74, 93, 97, 47, 119, 72, 58], ⟨27, true, (150287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [75, 94, 98, 48, 53, 31, 112], ⟨17, true, (24549/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [76, 95, 99, 49, 55, 83], ⟨247, false, (271561/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [77, 96, 100, 50, 111, 30, 54], ⟨127, true, (247367/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [78, 97, 101, 51, 66, 29], ⟨279, true, (108899/500000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (108899/500000)⟩, ⟨127, true, (247367/1000000)⟩, ⟨247, false, (271561/500000)⟩, ⟨17, true, (24549/125000)⟩, ⟨27, true, (150287/1000000)⟩, ⟨37, true, (100257/250000)⟩, ⟨378, true, (132821/1000000)⟩, ⟨368, true, (102473/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [79, 98, 102, 52, 109, 60, 54], ⟨137, true, (244229/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [79, 99, 101, 45, 65, 52, 24], ⟨167, true, (182253/1000000)⟩⟩, ⟨.polynomial 60, [22, 13], ⟨249, true, (733103/1000000)⟩⟩, ⟨.polynomial 62, [121, 118, 27], ⟨48, true, (183189/500000)⟩⟩, ⟨.polynomial 63, [121, 7, 105], ⟨15, true, (47799/125000)⟩⟩, ⟨.polynomial 100, [48, 120, 18], ⟨58, true, (524719/1000000)⟩⟩, ⟨.polynomial 64, [24, 121, 57], ⟨18, true, (214631/500000)⟩⟩, ⟨.polynomial 65, [24, 122, 19], ⟨78, true, (435497/1000000)⟩⟩]
def state64 : List Endpoint := [⟨78, true, (435497/1000000)⟩, ⟨18, true, (214631/500000)⟩, ⟨58, true, (524719/1000000)⟩, ⟨15, true, (47799/125000)⟩, ⟨48, true, (183189/500000)⟩, ⟨249, true, (733103/1000000)⟩, ⟨167, true, (182253/1000000)⟩, ⟨137, true, (244229/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨78, true, (435497/1000000)⟩, ⟨18, true, (214631/500000)⟩, ⟨58, true, (524719/1000000)⟩, ⟨15, true, (47799/125000)⟩, ⟨48, true, (183189/500000)⟩, ⟨249, true, (733103/1000000)⟩, ⟨167, true, (182253/1000000)⟩, ⟨137, true, (244229/1000000)⟩, ⟨279, true, (108899/500000)⟩, ⟨127, true, (247367/1000000)⟩, ⟨247, false, (271561/500000)⟩, ⟨17, true, (24549/125000)⟩, ⟨27, true, (150287/1000000)⟩, ⟨37, true, (100257/250000)⟩, ⟨378, true, (132821/1000000)⟩, ⟨368, true, (102473/1000000)⟩, ⟨689, false, (462919/1000000)⟩, ⟨269, true, (180581/1000000)⟩, ⟨689, true, (30873/125000)⟩, ⟨678, true, (193537/1000000)⟩, ⟨568, true, (24041/100000)⟩, ⟨469, true, (99671/250000)⟩, ⟨456, true, (234257/1000000)⟩, ⟨69, true, (212883/1000000)⟩, ⟨16, true, (185761/1000000)⟩, ⟨236, true, (33159/250000)⟩, ⟨267, true, (26577/250000)⟩, ⟨247, true, (9773/25000)⟩, ⟨347, true, (5011/20000)⟩, ⟨13, true, (95411/250000)⟩, ⟨158, true, (460267/1000000)⟩, ⟨489, true, (379601/1000000)⟩, ⟨379, true, (3823/31250)⟩, ⟨257, true, (25819/200000)⟩, ⟨356, true, (187873/1000000)⟩, ⟨346, true, (87421/500000)⟩, ⟨369, true, (150189/1000000)⟩, ⟨268, true, (4589/40000)⟩, ⟨126, true, (164473/1000000)⟩, ⟨129, true, (124111/1000000)⟩, ⟨248, true, (22951/125000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 34, 35, 36, 47, 50, 53, 54, 55, 57, 58, 64, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 94, [82, 23, 18], ⟨89, true, (552867/1000000)⟩⟩, ⟨.polynomial 95, [26, 79, 35], ⟨235, true, (413509/1000000)⟩⟩, ⟨.polynomial 66, [27, 40, 75], ⟨123, true, (390109/1000000)⟩⟩, ⟨.polynomial 68, [28, 20, 39], ⟨239, true, (231703/500000)⟩⟩, ⟨.polynomial 0, [83, 82, 26], ⟨245, true, (420257/1000000)⟩⟩, ⟨.polynomial 1, [38, 14, 73], ⟨125, true, (234731/500000)⟩⟩, ⟨.polynomial 69, [84, 43, 26], ⟨258, true, (89627/200000)⟩⟩, ⟨.polynomial 70, [33, 44, 26], ⟨278, true, (41457/100000)⟩⟩]
def state65 : List Endpoint := [⟨278, true, (41457/100000)⟩, ⟨258, true, (89627/200000)⟩, ⟨125, true, (234731/500000)⟩, ⟨245, true, (420257/1000000)⟩, ⟨239, true, (231703/500000)⟩, ⟨123, true, (390109/1000000)⟩, ⟨235, true, (413509/1000000)⟩, ⟨89, true, (552867/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 71, [45, 25, 26], ⟨289, true, (54229/100000)⟩⟩, ⟨.polynomial 2, [37, 41, 78], ⟨349, true, (232943/500000)⟩⟩, ⟨.polynomial 73, [78, 53, 16], ⟨156, true, (76033/200000)⟩⟩, ⟨.polynomial 4, [102, 50, 101, 16, 65], ⟨29, true, (30481/250000)⟩⟩, ⟨.polynomial 74, [93, 17, 8, 52, 63], ⟨234, true, (8773/50000)⟩⟩, ⟨.polynomial 75, [92, 21, 18, 39, 23], ⟨269, true, (180787/1000000)⟩⟩, ⟨.polynomial 96, [12, 89, 95, 91, 71], ⟨358, true, (22953/200000)⟩⟩, ⟨.polynomial 9, [12, 90, 96, 91, 72], ⟨138, true, (87367/500000)⟩⟩]
def state66 : List Endpoint := [⟨138, true, (87367/500000)⟩, ⟨358, true, (22953/200000)⟩, ⟨269, true, (180787/1000000)⟩, ⟨234, true, (8773/50000)⟩, ⟨29, true, (30481/250000)⟩, ⟨156, true, (76033/200000)⟩, ⟨349, true, (232943/500000)⟩, ⟨289, true, (54229/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 10, [97, 6, 12, 91, 73], ⟨389, true, (182341/1000000)⟩⟩, ⟨.polynomial 78, [4, 48, 22, 92, 67], ⟨248, true, (92253/500000)⟩⟩, ⟨.polynomial 14, [47, 59, 21, 94, 67], ⟨14, true, (362503/1000000)⟩⟩, ⟨.polynomial 16, [7, 89, 102, 24, 80], ⟨129, true, (124199/1000000)⟩⟩, ⟨.polynomial 17, [103, 51, 19, 90, 81], ⟨189, true, (46073/200000)⟩⟩, ⟨.polynomial 97, [17, 91, 1, 11, 74], ⟨139, true, (214257/1000000)⟩⟩, ⟨.polynomial 18, [27, 87, 13, 91, 68], ⟨279, true, (873/4000)⟩⟩, ⟨.polynomial 20, [88, 109, 54, 107, 92, 25, 82], ⟨478, true, (97059/500000)⟩⟩]
def state67 : List Endpoint := [⟨478, true, (97059/500000)⟩, ⟨279, true, (873/4000)⟩, ⟨139, true, (214257/1000000)⟩, ⟨189, true, (46073/200000)⟩, ⟨129, true, (124199/1000000)⟩, ⟨14, true, (362503/1000000)⟩, ⟨248, true, (92253/500000)⟩, ⟨389, true, (182341/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 83, [97, 17, 39, 18, 8, 102, 80], ⟨168, true, (75511/500000)⟩⟩, ⟨.polynomial 84, [99, 114, 28, 50, 54, 103, 89], ⟨126, true, (2061/12500)⟩⟩, ⟨.polynomial 85, [101, 12, 57, 51, 9, 105, 76], ⟨268, true, (7197/62500)⟩⟩, ⟨.polynomial 98, [106, 34, 53, 103, 54, 100, 82], ⟨467, true, (184313/1000000)⟩⟩, ⟨.polynomial 29, [98, 53, 8, 63, 33, 101, 82], ⟨369, true, (75249/500000)⟩⟩, ⟨.polynomial 87, [11, 0, 60, 54, 34, 44, 80], ⟨346, true, (175433/1000000)⟩⟩, ⟨.polynomial 103, [24, 45, 60, 55, 23, 103, 82], ⟨356, true, (94449/500000)⟩⟩, ⟨.polynomial 88, [115, 62, 31, 103, 33, 100, 92], ⟨578, true, (151431/1000000)⟩⟩]
def state68 : List Endpoint := [⟨578, true, (151431/1000000)⟩, ⟨356, true, (94449/500000)⟩, ⟨346, true, (175433/1000000)⟩, ⟨369, true, (75249/500000)⟩, ⟨467, true, (184313/1000000)⟩, ⟨268, true, (7197/62500)⟩, ⟨126, true, (2061/12500)⟩, ⟨168, true, (75511/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [123, 21, 13, 110, 122, 54, 86], ⟨56, true, (19161/100000)⟩⟩, ⟨.polynomial 32, [124, 100, 38, 117, 21, 75, 94], ⟨257, true, (129159/1000000)⟩⟩, ⟨.polynomial 104, [109, 20, 16, 5, 115, 55, 50], ⟨234, true, (176399/1000000)⟩⟩, ⟨.polynomial 34, [115, 100, 105, 27, 15, 11, 88], ⟨178, true, (217383/1000000)⟩⟩, ⟨.polynomial 35, [17, 101, 37, 105, 40, 102, 83], ⟨79, true, (369/2000)⟩⟩, ⟨.polynomial 36, [113, 102, 21, 106, 112, 103, 84], ⟨379, true, (122371/1000000)⟩⟩, ⟨.polynomial 89, [125, 123, 8], ⟨34, true, (361433/1000000)⟩⟩, ⟨.polynomial 90, [126, 62, 10], ⟨39, true, (456381/1000000)⟩⟩]
def state69 : List Endpoint := [⟨39, true, (456381/1000000)⟩, ⟨34, true, (361433/1000000)⟩, ⟨379, true, (122371/1000000)⟩, ⟨79, true, (369/2000)⟩, ⟨178, true, (217383/1000000)⟩, ⟨234, true, (176399/1000000)⟩, ⟨257, true, (129159/1000000)⟩, ⟨56, true, (19161/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨39, true, (456381/1000000)⟩, ⟨34, true, (361433/1000000)⟩, ⟨379, true, (122371/1000000)⟩, ⟨79, true, (369/2000)⟩, ⟨178, true, (217383/1000000)⟩, ⟨234, true, (176399/1000000)⟩, ⟨257, true, (129159/1000000)⟩, ⟨56, true, (19161/100000)⟩, ⟨578, true, (151431/1000000)⟩, ⟨356, true, (94449/500000)⟩, ⟨346, true, (175433/1000000)⟩, ⟨369, true, (75249/500000)⟩, ⟨467, true, (184313/1000000)⟩, ⟨268, true, (7197/62500)⟩, ⟨126, true, (2061/12500)⟩, ⟨168, true, (75511/500000)⟩, ⟨478, true, (97059/500000)⟩, ⟨279, true, (873/4000)⟩, ⟨139, true, (214257/1000000)⟩, ⟨189, true, (46073/200000)⟩, ⟨129, true, (124199/1000000)⟩, ⟨14, true, (362503/1000000)⟩, ⟨248, true, (92253/500000)⟩, ⟨389, true, (182341/1000000)⟩, ⟨138, true, (87367/500000)⟩, ⟨358, true, (22953/200000)⟩, ⟨269, true, (180787/1000000)⟩, ⟨29, true, (30481/250000)⟩, ⟨156, true, (76033/200000)⟩, ⟨245, true, (420257/1000000)⟩, ⟨15, true, (47799/125000)⟩, ⟨48, true, (183189/500000)⟩, ⟨249, true, (733103/1000000)⟩, ⟨247, false, (271561/500000)⟩, ⟨17, true, (24549/125000)⟩, ⟨27, true, (150287/1000000)⟩, ⟨37, true, (100257/250000)⟩, ⟨378, true, (132821/1000000)⟩, ⟨689, true, (30873/125000)⟩, ⟨678, true, (193537/1000000)⟩, ⟨568, true, (24041/100000)⟩, ⟨69, true, (212883/1000000)⟩, ⟨16, true, (185761/1000000)⟩, ⟨236, true, (33159/250000)⟩, ⟨267, true, (26577/250000)⟩, ⟨347, true, (5011/20000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨28, true, (16377/125000)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨145, false, (249792636729/500000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (3465177459/6250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 35, 43, 44, 45, 50, 51, 52, 53, 54, 58, 59, 60, 63, 64, 65, 66, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 40, [89, 3, 72], ⟨59, true, (741/2000)⟩⟩, ⟨.polynomial 41, [43, 88, 16], ⟨18, true, (429783/1000000)⟩⟩, ⟨.polynomial 92, [45, 28, 13], ⟨239, true, (463921/1000000)⟩⟩, ⟨.polynomial 93, [86, 16, 43], ⟨258, true, (224281/500000)⟩⟩, ⟨.polynomial 46, [18, 17, 19], ⟨128, true, (215527/500000)⟩⟩, ⟨.polynomial 47, [49, 18, 44], ⟨278, true, (414997/1000000)⟩⟩, ⟨.polynomial 48, [19, 32, 44], ⟨289, true, (542923/1000000)⟩⟩, ⟨.polynomial 49, [52, 9, 81], ⟨349, true, (465921/1000000)⟩⟩]
def state70 : List Endpoint := [⟨349, true, (465921/1000000)⟩, ⟨289, true, (542923/1000000)⟩, ⟨278, true, (414997/1000000)⟩, ⟨128, true, (215527/500000)⟩, ⟨258, true, (224281/500000)⟩, ⟨239, true, (463921/1000000)⟩, ⟨18, true, (429783/1000000)⟩, ⟨59, true, (741/2000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 51, [24, 82, 78], ⟨489, true, (190059/500000)⟩⟩, ⟨.polynomial 52, [82, 17, 13], ⟨158, true, (230907/500000)⟩⟩, ⟨.polynomial 57, [40], ⟨13, true, (47799/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 22, 52, 103, 42, 91, 2], ⟨468, true, (180647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [79, 0, 99, 102, 100, 87, 31], ⟨169, true, (148423/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [78, 86, 47, 102, 14, 95, 94], ⟨347, true, (3133/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [78, 86, 17, 103, 110, 43, 46], ⟨247, true, (4889/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [79, 87, 18, 104, 109, 98, 41], ⟨267, true, (106403/1000000)⟩⟩]
def state71 : List Endpoint := [⟨267, true, (106403/1000000)⟩, ⟨247, true, (4889/12500)⟩, ⟨347, true, (3133/12500)⟩, ⟨169, true, (148423/1000000)⟩, ⟨468, true, (180647/1000000)⟩, ⟨13, true, (47799/125000)⟩, ⟨158, true, (230907/500000)⟩, ⟨489, true, (190059/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 54, 57, 103, 113, 102, 13], ⟨236, true, (66381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [78, 26, 100, 0, 112, 6, 47], ⟨16, true, (186053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [79, 27, 101, 1, 53, 54, 107], ⟨67, true, (149213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [80, 28, 102, 2, 46, 19, 18], ⟨69, true, (213229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [80, 98, 34, 3, 49, 102, 66], ⟨456, true, (234291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 99, 35, 4, 53, 13, 96], ⟨469, true, (398931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [82, 100, 36, 5, 18, 47, 12], ⟨568, true, (241373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 101, 37, 6, 17, 60, 27], ⟨678, true, (38867/200000)⟩⟩]
def state72 : List Endpoint := [⟨678, true, (38867/200000)⟩, ⟨568, true, (241373/1000000)⟩, ⟨469, true, (398931/1000000)⟩, ⟨456, true, (234291/1000000)⟩, ⟨69, true, (213229/1000000)⟩, ⟨67, true, (149213/1000000)⟩, ⟨16, true, (186053/1000000)⟩, ⟨236, true, (66381/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 102, 38, 7, 41, 26, 95], ⟨679, true, (120073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 39, 8, 18, 48, 44], ⟨689, true, (123931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [59, 38, 10, 110, 58, 43], ⟨269, true, (180993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [60, 39, 11, 111, 83, 18, 97], ⟨689, false, (115601/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 6, 1, 112, 114, 108, 51], ⟨368, true, (6407/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 103, 46, 14, 115, 109, 52], ⟨378, true, (133003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 103, 106, 77, 31, 123, 19], ⟨37, true, (401541/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [82, 101, 105, 47, 127, 80, 58], ⟨27, true, (150359/1000000)⟩⟩]
def state73 : List Endpoint := [⟨27, true, (150359/1000000)⟩, ⟨37, true, (401541/1000000)⟩, ⟨378, true, (133003/1000000)⟩, ⟨368, true, (6407/62500)⟩, ⟨689, false, (115601/250000)⟩, ⟨269, true, (180993/1000000)⟩, ⟨689, true, (123931/500000)⟩, ⟨679, true, (120073/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨27, true, (150359/1000000)⟩, ⟨37, true, (401541/1000000)⟩, ⟨378, true, (133003/1000000)⟩, ⟨368, true, (6407/62500)⟩, ⟨689, false, (115601/250000)⟩, ⟨269, true, (180993/1000000)⟩, ⟨689, true, (123931/500000)⟩, ⟨679, true, (120073/1000000)⟩, ⟨678, true, (38867/200000)⟩, ⟨568, true, (241373/1000000)⟩, ⟨469, true, (398931/1000000)⟩, ⟨456, true, (234291/1000000)⟩, ⟨69, true, (213229/1000000)⟩, ⟨67, true, (149213/1000000)⟩, ⟨16, true, (186053/1000000)⟩, ⟨236, true, (66381/500000)⟩, ⟨267, true, (106403/1000000)⟩, ⟨247, true, (4889/12500)⟩, ⟨347, true, (3133/12500)⟩, ⟨169, true, (148423/1000000)⟩, ⟨468, true, (180647/1000000)⟩, ⟨13, true, (47799/125000)⟩, ⟨158, true, (230907/500000)⟩, ⟨489, true, (190059/500000)⟩, ⟨289, true, (542923/1000000)⟩, ⟨128, true, (215527/500000)⟩, ⟨18, true, (429783/1000000)⟩, ⟨379, true, (122371/1000000)⟩, ⟨234, true, (176399/1000000)⟩, ⟨257, true, (129159/1000000)⟩, ⟨56, true, (19161/100000)⟩, ⟨578, true, (151431/1000000)⟩, ⟨356, true, (94449/500000)⟩, ⟨346, true, (175433/1000000)⟩, ⟨369, true, (75249/500000)⟩, ⟨268, true, (7197/62500)⟩, ⟨126, true, (2061/12500)⟩, ⟨168, true, (75511/500000)⟩, ⟨478, true, (97059/500000)⟩, ⟨139, true, (214257/1000000)⟩, ⟨129, true, (124199/1000000)⟩, ⟨14, true, (362503/1000000)⟩, ⟨248, true, (92253/500000)⟩, ⟨138, true, (87367/500000)⟩, ⟨156, true, (76033/200000)⟩, ⟨249, true, (733103/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 52, 53, 54, 56, 60, 64, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [50, 68, 72, 38, 41, 26, 86], ⟨17, true, (787/4000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [51, 69, 73, 39, 43, 57], ⟨247, false, (67871/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [52, 70, 74, 40, 85, 27, 42], ⟨127, true, (247657/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [53, 71, 75, 41, 48, 27], ⟨279, true, (218359/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [54, 72, 76, 42, 83, 47, 43], ⟨137, true, (244583/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [54, 73, 75, 36, 49, 42, 24], ⟨167, true, (182527/1000000)⟩⟩, ⟨.polynomial 60, [22, 13], ⟨249, true, (366663/500000)⟩⟩, ⟨.polynomial 62, [95, 92, 27], ⟨48, true, (366647/1000000)⟩⟩]
def state74 : List Endpoint := [⟨48, true, (366647/1000000)⟩, ⟨249, true, (366663/500000)⟩, ⟨167, true, (182527/1000000)⟩, ⟨137, true, (244583/1000000)⟩, ⟨279, true, (218359/1000000)⟩, ⟨127, true, (247657/1000000)⟩, ⟨247, false, (67871/125000)⟩, ⟨17, true, (787/4000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 63, [95, 7, 79], ⟨15, true, (1531/4000)⟩⟩, ⟨.polynomial 100, [39, 94, 18], ⟨58, true, (525983/1000000)⟩⟩, ⟨.polynomial 64, [24, 95, 47], ⟨18, true, (17203/40000)⟩⟩, ⟨.polynomial 65, [24, 96, 19], ⟨78, true, (109137/250000)⟩⟩, ⟨.polynomial 94, [97, 24, 18], ⟨89, true, (554091/1000000)⟩⟩, ⟨.polynomial 95, [28, 94, 45], ⟨235, true, (20733/50000)⟩⟩, ⟨.polynomial 66, [29, 50, 90], ⟨123, true, (195321/500000)⟩⟩, ⟨.polynomial 68, [30, 20, 49], ⟨239, true, (464253/1000000)⟩⟩]
def state75 : List Endpoint := [⟨239, true, (464253/1000000)⟩, ⟨123, true, (195321/500000)⟩, ⟨235, true, (20733/50000)⟩, ⟨89, true, (554091/1000000)⟩, ⟨78, true, (109137/250000)⟩, ⟨18, true, (17203/40000)⟩, ⟨58, true, (525983/1000000)⟩, ⟨15, true, (1531/4000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 0, [98, 97, 27], ⟨245, true, (420291/1000000)⟩⟩, ⟨.polynomial 1, [46, 14, 88], ⟨125, true, (58727/125000)⟩⟩, ⟨.polynomial 69, [99, 53, 27], ⟨258, true, (17981/40000)⟩⟩, ⟨.polynomial 70, [35, 54, 27], ⟨278, true, (41589/100000)⟩⟩, ⟨.polynomial 71, [55, 25, 26], ⟨289, true, (544007/1000000)⟩⟩, ⟨.polynomial 2, [39, 48, 93], ⟨349, true, (466011/1000000)⟩⟩, ⟨.polynomial 73, [93, 70, 16], ⟨156, true, (380439/1000000)⟩⟩, ⟨.polynomial 4, [116, 63, 115, 16, 80], ⟨29, true, (121977/1000000)⟩⟩]
def state76 : List Endpoint := [⟨29, true, (121977/1000000)⟩, ⟨156, true, (380439/1000000)⟩, ⟨349, true, (466011/1000000)⟩, ⟨289, true, (544007/1000000)⟩, ⟨278, true, (41589/100000)⟩, ⟨258, true, (17981/40000)⟩, ⟨125, true, (58727/125000)⟩, ⟨245, true, (420291/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 75, [106, 20, 17, 40, 22], ⟨269, true, (181107/1000000)⟩⟩, ⟨.polynomial 96, [11, 103, 109, 105, 85], ⟨358, true, (114991/1000000)⟩⟩, ⟨.polynomial 9, [11, 104, 110, 105, 86], ⟨138, true, (174839/1000000)⟩⟩, ⟨.polynomial 10, [111, 5, 11, 105, 87], ⟨389, true, (45633/250000)⟩⟩, ⟨.polynomial 78, [56, 51, 21, 106, 81], ⟨248, true, (185147/1000000)⟩⟩, ⟨.polynomial 14, [50, 75, 20, 108, 81], ⟨14, true, (362977/1000000)⟩⟩, ⟨.polynomial 16, [6, 103, 116, 23, 94], ⟨129, true, (62121/500000)⟩⟩, ⟨.polynomial 17, [117, 54, 18, 104, 95], ⟨189, true, (230839/1000000)⟩⟩]
def state77 : List Endpoint := [⟨189, true, (230839/1000000)⟩, ⟨129, true, (62121/500000)⟩, ⟨14, true, (362977/1000000)⟩, ⟨248, true, (185147/1000000)⟩, ⟨389, true, (45633/250000)⟩, ⟨138, true, (174839/1000000)⟩, ⟨358, true, (114991/1000000)⟩, ⟨269, true, (181107/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨189, true, (230839/1000000)⟩, ⟨129, true, (62121/500000)⟩, ⟨14, true, (362977/1000000)⟩, ⟨248, true, (185147/1000000)⟩, ⟨389, true, (45633/250000)⟩, ⟨138, true, (174839/1000000)⟩, ⟨358, true, (114991/1000000)⟩, ⟨269, true, (181107/1000000)⟩, ⟨29, true, (121977/1000000)⟩, ⟨156, true, (380439/1000000)⟩, ⟨349, true, (466011/1000000)⟩, ⟨289, true, (544007/1000000)⟩, ⟨278, true, (41589/100000)⟩, ⟨258, true, (17981/40000)⟩, ⟨125, true, (58727/125000)⟩, ⟨245, true, (420291/1000000)⟩, ⟨239, true, (464253/1000000)⟩, ⟨78, true, (109137/250000)⟩, ⟨18, true, (17203/40000)⟩, ⟨58, true, (525983/1000000)⟩, ⟨15, true, (1531/4000)⟩, ⟨48, true, (366647/1000000)⟩, ⟨249, true, (366663/500000)⟩, ⟨137, true, (244583/1000000)⟩, ⟨247, false, (67871/125000)⟩, ⟨17, true, (787/4000)⟩, ⟨27, true, (150359/1000000)⟩, ⟨37, true, (401541/1000000)⟩, ⟨378, true, (133003/1000000)⟩, ⟨368, true, (6407/62500)⟩, ⟨689, false, (115601/250000)⟩, ⟨689, true, (123931/500000)⟩, ⟨678, true, (38867/200000)⟩, ⟨568, true, (241373/1000000)⟩, ⟨469, true, (398931/1000000)⟩, ⟨456, true, (234291/1000000)⟩, ⟨69, true, (213229/1000000)⟩, ⟨16, true, (186053/1000000)⟩, ⟨236, true, (66381/500000)⟩, ⟨267, true, (106403/1000000)⟩, ⟨247, true, (4889/12500)⟩, ⟨347, true, (3133/12500)⟩, ⟨13, true, (47799/125000)⟩, ⟨158, true, (230907/500000)⟩, ⟨489, true, (190059/500000)⟩, ⟨346, true, (175433/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨48, false, (272388971/502000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 27, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 53, 54, 55, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 97, [16, 73, 1, 10, 56], ⟨139, true, (214569/1000000)⟩⟩, ⟨.polynomial 18, [23, 69, 12, 73, 51], ⟨279, true, (109291/500000)⟩⟩, ⟨.polynomial 20, [70, 91, 46, 89, 74, 21, 64], ⟨478, true, (19439/100000)⟩⟩, ⟨.polynomial 83, [79, 16, 32, 17, 8, 84, 62], ⟨168, true, (75649/500000)⟩⟩, ⟨.polynomial 84, [81, 95, 24, 42, 46, 85, 71], ⟨126, true, (165079/1000000)⟩⟩, ⟨.polynomial 85, [83, 12, 49, 43, 9, 87, 58], ⟨268, true, (7211/62500)⟩⟩, ⟨.polynomial 98, [88, 29, 45, 85, 46, 82, 64], ⟨467, true, (46119/250000)⟩⟩, ⟨.polynomial 29, [80, 45, 8, 52, 29, 83, 64], ⟨369, true, (7533/50000)⟩⟩]
def state78 : List Endpoint := [⟨369, true, (7533/50000)⟩, ⟨467, true, (46119/250000)⟩, ⟨268, true, (7211/62500)⟩, ⟨126, true, (165079/1000000)⟩, ⟨168, true, (75649/500000)⟩, ⟨478, true, (19439/100000)⟩, ⟨279, true, (109291/500000)⟩, ⟨139, true, (214569/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [11, 0, 52, 46, 30, 37, 62], ⟨346, true, (17577/100000)⟩⟩, ⟨.polynomial 103, [23, 38, 52, 47, 22, 85, 64], ⟨356, true, (94729/500000)⟩⟩, ⟨.polynomial 88, [97, 54, 27, 85, 29, 82, 74], ⟨578, true, (151751/1000000)⟩⟩, ⟨.polynomial 99, [104, 20, 13, 92, 103, 46, 68], ⟨56, true, (191757/1000000)⟩⟩, ⟨.polynomial 32, [105, 82, 34, 99, 20, 59, 76], ⟨257, true, (12919/100000)⟩⟩, ⟨.polynomial 104, [91, 20, 16, 5, 97, 47, 43], ⟨234, true, (176983/1000000)⟩⟩, ⟨.polynomial 34, [97, 82, 87, 26, 15, 11, 70], ⟨178, true, (54463/250000)⟩⟩, ⟨.polynomial 35, [17, 83, 33, 87, 36, 84, 66], ⟨79, true, (46187/250000)⟩⟩]
def state79 : List Endpoint := [⟨79, true, (46187/250000)⟩, ⟨178, true, (54463/250000)⟩, ⟨234, true, (176983/1000000)⟩, ⟨257, true, (12919/100000)⟩, ⟨56, true, (191757/1000000)⟩, ⟨578, true, (151751/1000000)⟩, ⟨356, true, (94729/500000)⟩, ⟨346, true, (17577/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 36, [95, 84, 21, 88, 94, 85, 67], ⟨379, true, (30597/250000)⟩⟩, ⟨.polynomial 89, [107, 105, 8], ⟨34, true, (36177/100000)⟩⟩, ⟨.polynomial 90, [108, 54, 10], ⟨39, true, (456889/1000000)⟩⟩, ⟨.polynomial 40, [106, 3, 89], ⟨59, true, (92687/250000)⟩⟩, ⟨.polynomial 41, [57, 105, 16], ⟨18, true, (430351/1000000)⟩⟩, ⟨.polynomial 92, [59, 28, 13], ⟨239, true, (464529/1000000)⟩⟩, ⟨.polynomial 93, [103, 16, 55], ⟨258, true, (449749/1000000)⟩⟩, ⟨.polynomial 46, [18, 17, 19], ⟨128, true, (431753/1000000)⟩⟩]
def state80 : List Endpoint := [⟨128, true, (431753/1000000)⟩, ⟨258, true, (449749/1000000)⟩, ⟨239, true, (464529/1000000)⟩, ⟨18, true, (430351/1000000)⟩, ⟨59, true, (92687/250000)⟩, ⟨39, true, (456889/1000000)⟩, ⟨34, true, (36177/100000)⟩, ⟨379, true, (30597/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 47, [63, 18, 56], ⟨278, true, (208057/500000)⟩⟩, ⟨.polynomial 48, [19, 32, 56], ⟨289, true, (108869/200000)⟩⟩, ⟨.polynomial 49, [67, 9, 98], ⟨349, true, (116507/250000)⟩⟩, ⟨.polynomial 51, [24, 99, 95], ⟨489, true, (38039/100000)⟩⟩, ⟨.polynomial 52, [99, 17, 13], ⟨158, true, (462603/1000000)⟩⟩, ⟨.polynomial 57, [49], ⟨13, true, (1531/4000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [96, 22, 66, 120, 51, 108, 2], ⟨468, true, (180789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [96, 0, 116, 119, 117, 104, 31], ⟨169, true, (18563/125000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (18563/125000)⟩, ⟨468, true, (180789/1000000)⟩, ⟨13, true, (1531/4000)⟩, ⟨158, true, (462603/1000000)⟩, ⟨489, true, (38039/100000)⟩, ⟨349, true, (116507/250000)⟩, ⟨289, true, (108869/200000)⟩, ⟨278, true, (208057/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 103, 57, 119, 14, 112, 111], ⟨347, true, (62673/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [95, 103, 17, 120, 126, 48, 55], ⟨247, true, (195611/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [96, 104, 18, 121, 125, 115, 41], ⟨267, true, (26613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [96, 66, 71, 120, 129, 119, 13], ⟨236, true, (132827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [95, 26, 117, 0, 128, 6, 56], ⟨16, true, (37239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [96, 27, 118, 1, 63, 64, 124], ⟨67, true, (74673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [97, 28, 119, 2, 46, 19, 18], ⟨69, true, (106701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [97, 115, 34, 3, 54, 119, 85], ⟨456, true, (234309/1000000)⟩⟩]
def state82 : List Endpoint := [⟨456, true, (234309/1000000)⟩, ⟨69, true, (106701/500000)⟩, ⟨67, true, (74673/500000)⟩, ⟨16, true, (37239/200000)⟩, ⟨236, true, (132827/1000000)⟩, ⟨267, true, (26613/250000)⟩, ⟨247, true, (195611/500000)⟩, ⟨347, true, (62673/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨456, true, (234309/1000000)⟩, ⟨69, true, (106701/500000)⟩, ⟨67, true, (74673/500000)⟩, ⟨16, true, (37239/200000)⟩, ⟨236, true, (132827/1000000)⟩, ⟨267, true, (26613/250000)⟩, ⟨247, true, (195611/500000)⟩, ⟨347, true, (62673/250000)⟩, ⟨169, true, (18563/125000)⟩, ⟨468, true, (180789/1000000)⟩, ⟨13, true, (1531/4000)⟩, ⟨158, true, (462603/1000000)⟩, ⟨489, true, (38039/100000)⟩, ⟨349, true, (116507/250000)⟩, ⟨289, true, (108869/200000)⟩, ⟨278, true, (208057/500000)⟩, ⟨128, true, (431753/1000000)⟩, ⟨258, true, (449749/1000000)⟩, ⟨18, true, (430351/1000000)⟩, ⟨379, true, (30597/250000)⟩, ⟨178, true, (54463/250000)⟩, ⟨234, true, (176983/1000000)⟩, ⟨257, true, (12919/100000)⟩, ⟨56, true, (191757/1000000)⟩, ⟨578, true, (151751/1000000)⟩, ⟨356, true, (94729/500000)⟩, ⟨346, true, (17577/100000)⟩, ⟨369, true, (7533/50000)⟩, ⟨467, true, (46119/250000)⟩, ⟨268, true, (7211/62500)⟩, ⟨126, true, (165079/1000000)⟩, ⟨168, true, (75649/500000)⟩, ⟨478, true, (19439/100000)⟩, ⟨279, true, (109291/500000)⟩, ⟨139, true, (214569/1000000)⟩, ⟨189, true, (230839/1000000)⟩, ⟨129, true, (62121/500000)⟩, ⟨14, true, (362977/1000000)⟩, ⟨248, true, (185147/1000000)⟩, ⟨389, true, (45633/250000)⟩, ⟨138, true, (174839/1000000)⟩, ⟨358, true, (114991/1000000)⟩, ⟨156, true, (380439/1000000)⟩, ⟨249, true, (366663/500000)⟩, ⟨247, false, (67871/125000)⟩, ⟨378, true, (133003/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨589, false, (319510683103/500000000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 62, 64, 68, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [58, 75, 30, 4, 43, 13, 72], ⟨469, true, (79811/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [59, 76, 31, 5, 18, 42, 12], ⟨568, true, (48381/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 77, 32, 6, 17, 47, 22], ⟨678, true, (194731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 78, 33, 7, 36, 22, 71], ⟨679, true, (60069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 79, 34, 8, 18, 43, 39], ⟨689, true, (62077/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 33, 10, 86, 48, 38], ⟨269, true, (181211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [62, 5, 0, 87, 89, 83, 45], ⟨368, true, (25633/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [57, 74, 78, 39, 44, 25, 92], ⟨17, true, (3077/15625)⟩⟩]
def state83 : List Endpoint := [⟨17, true, (3077/15625)⟩, ⟨368, true, (25633/250000)⟩, ⟨269, true, (181211/1000000)⟩, ⟨689, true, (62077/250000)⟩, ⟨679, true, (60069/500000)⟩, ⟨678, true, (194731/1000000)⟩, ⟨568, true, (48381/200000)⟩, ⟨469, true, (79811/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [58, 75, 79, 40, 46, 64], ⟨247, false, (271429/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 76, 80, 41, 91, 25, 45], ⟨127, true, (49561/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [60, 77, 81, 42, 53, 24], ⟨279, true, (2733/12500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [61, 78, 82, 43, 89, 51, 45], ⟨137, true, (244763/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 79, 81, 36, 54, 43, 20], ⟨167, true, (36533/200000)⟩⟩, ⟨.polynomial 60, [18, 9], ⟨249, true, (2292/3125)⟩⟩, ⟨.polynomial 62, [101, 98, 23], ⟨48, true, (366789/1000000)⟩⟩, ⟨.polynomial 63, [101, 7, 85], ⟨15, true, (23933/62500)⟩⟩]
def state84 : List Endpoint := [⟨15, true, (23933/62500)⟩, ⟨48, true, (366789/1000000)⟩, ⟨249, true, (2292/3125)⟩, ⟨167, true, (36533/200000)⟩, ⟨137, true, (244763/1000000)⟩, ⟨279, true, (2733/12500)⟩, ⟨127, true, (49561/200000)⟩, ⟨247, false, (271429/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 100, [39, 100, 14], ⟨58, true, (263331/500000)⟩⟩, ⟨.polynomial 64, [20, 101, 48], ⟨18, true, (430493/1000000)⟩⟩, ⟨.polynomial 65, [20, 102, 15], ⟨78, true, (437077/1000000)⟩⟩, ⟨.polynomial 94, [103, 20, 14], ⟨89, true, (55471/100000)⟩⟩, ⟨.polynomial 95, [24, 100, 45], ⟨235, true, (83057/200000)⟩⟩, ⟨.polynomial 66, [25, 51, 96], ⟨123, true, (195453/500000)⟩⟩, ⟨.polynomial 68, [26, 16, 49], ⟨239, true, (232349/500000)⟩⟩, ⟨.polynomial 1, [45, 13, 93], ⟨125, true, (93999/200000)⟩⟩]
def state85 : List Endpoint := [⟨125, true, (93999/200000)⟩, ⟨239, true, (232349/500000)⟩, ⟨123, true, (195453/500000)⟩, ⟨235, true, (83057/200000)⟩, ⟨89, true, (55471/100000)⟩, ⟨78, true, (437077/1000000)⟩, ⟨18, true, (430493/1000000)⟩, ⟨58, true, (263331/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨125, true, (93999/200000)⟩, ⟨239, true, (232349/500000)⟩, ⟨123, true, (195453/500000)⟩, ⟨235, true, (83057/200000)⟩, ⟨89, true, (55471/100000)⟩, ⟨78, true, (437077/1000000)⟩, ⟨18, true, (430493/1000000)⟩, ⟨58, true, (263331/500000)⟩, ⟨15, true, (23933/62500)⟩, ⟨48, true, (366789/1000000)⟩, ⟨249, true, (2292/3125)⟩, ⟨167, true, (36533/200000)⟩, ⟨137, true, (244763/1000000)⟩, ⟨279, true, (2733/12500)⟩, ⟨247, false, (271429/500000)⟩, ⟨17, true, (3077/15625)⟩, ⟨368, true, (25633/250000)⟩, ⟨269, true, (181211/1000000)⟩, ⟨689, true, (62077/250000)⟩, ⟨678, true, (194731/1000000)⟩, ⟨568, true, (48381/200000)⟩, ⟨456, true, (234309/1000000)⟩, ⟨69, true, (106701/500000)⟩, ⟨16, true, (37239/200000)⟩, ⟨236, true, (132827/1000000)⟩, ⟨267, true, (26613/250000)⟩, ⟨247, true, (195611/500000)⟩, ⟨347, true, (62673/250000)⟩, ⟨13, true, (1531/4000)⟩, ⟨158, true, (462603/1000000)⟩, ⟨489, true, (38039/100000)⟩, ⟨379, true, (30597/250000)⟩, ⟨234, true, (176983/1000000)⟩, ⟨346, true, (17577/100000)⟩, ⟨268, true, (7211/62500)⟩, ⟨129, true, (62121/500000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨567, true, (6557/62500)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨289, false, (873493/1000000)⟩, ⟨128, false, (7984818287/10000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨35, false, (414307/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (33877917099/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 34, 35, 36, 43, 45, 50, 53, 60, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [69, 34, 20], ⟨258, true, (450281/1000000)⟩⟩, ⟨.polynomial 70, [26, 35, 20], ⟨278, true, (416559/1000000)⟩⟩, ⟨.polynomial 71, [36, 19, 20], ⟨289, true, (108979/200000)⟩⟩, ⟨.polynomial 2, [30, 34, 63], ⟨349, true, (2913/6250)⟩⟩, ⟨.polynomial 73, [63, 42, 15], ⟨156, true, (380577/1000000)⟩⟩, ⟨.polynomial 4, [86, 40, 85, 15, 51], ⟨29, true, (30501/250000)⟩⟩, ⟨.polynomial 75, [76, 19, 16, 31, 20], ⟨269, true, (1133/6250)⟩⟩, ⟨.polynomial 96, [10, 73, 79, 75, 56], ⟨358, true, (57557/500000)⟩⟩]
def state86 : List Endpoint := [⟨358, true, (57557/500000)⟩, ⟨269, true, (1133/6250)⟩, ⟨29, true, (30501/250000)⟩, ⟨156, true, (380577/1000000)⟩, ⟨349, true, (2913/6250)⟩, ⟨289, true, (108979/200000)⟩, ⟨278, true, (416559/1000000)⟩, ⟨258, true, (450281/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 9, [10, 74, 80, 75, 57], ⟨138, true, (174891/1000000)⟩⟩, ⟨.polynomial 10, [81, 5, 10, 75, 58], ⟨389, true, (182633/1000000)⟩⟩, ⟨.polynomial 78, [42, 40, 20, 76, 52], ⟨248, true, (46383/250000)⟩⟩, ⟨.polynomial 14, [39, 47, 19, 78, 52], ⟨14, true, (45401/125000)⟩⟩, ⟨.polynomial 16, [6, 73, 86, 22, 65], ⟨129, true, (15533/125000)⟩⟩, ⟨.polynomial 17, [87, 43, 17, 74, 66], ⟨189, true, (231079/1000000)⟩⟩, ⟨.polynomial 18, [24, 70, 11, 74, 53], ⟨279, true, (109377/500000)⟩⟩, ⟨.polynomial 20, [71, 92, 45, 90, 75, 22, 66], ⟨478, true, (38907/200000)⟩⟩]
def state87 : List Endpoint := [⟨478, true, (38907/200000)⟩, ⟨279, true, (109377/500000)⟩, ⟨189, true, (231079/1000000)⟩, ⟨129, true, (15533/125000)⟩, ⟨14, true, (45401/125000)⟩, ⟨248, true, (46383/250000)⟩, ⟨389, true, (182633/1000000)⟩, ⟨138, true, (174891/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 83, [80, 15, 32, 16, 7, 85, 64], ⟨168, true, (37861/250000)⟩⟩, ⟨.polynomial 84, [82, 96, 25, 41, 45, 86, 72], ⟨126, true, (82589/500000)⟩⟩, ⟨.polynomial 85, [84, 11, 48, 42, 8, 88, 60], ⟨268, true, (23099/200000)⟩⟩, ⟨.polynomial 98, [89, 31, 44, 86, 45, 83, 66], ⟨467, true, (184559/1000000)⟩⟩, ⟨.polynomial 29, [81, 44, 7, 53, 30, 84, 66], ⟨369, true, (150749/1000000)⟩⟩, ⟨.polynomial 87, [10, 0, 51, 45, 31, 37, 64], ⟨346, true, (35191/200000)⟩⟩, ⟨.polynomial 103, [22, 38, 51, 46, 21, 86, 66], ⟨356, true, (189749/1000000)⟩⟩, ⟨.polynomial 88, [98, 53, 28, 86, 30, 83, 76], ⟨578, true, (75959/500000)⟩⟩]
def state88 : List Endpoint := [⟨578, true, (75959/500000)⟩, ⟨356, true, (189749/1000000)⟩, ⟨346, true, (35191/200000)⟩, ⟨369, true, (150749/1000000)⟩, ⟨467, true, (184559/1000000)⟩, ⟨268, true, (23099/200000)⟩, ⟨126, true, (82589/500000)⟩, ⟨168, true, (37861/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨578, true, (75959/500000)⟩, ⟨356, true, (189749/1000000)⟩, ⟨346, true, (35191/200000)⟩, ⟨369, true, (150749/1000000)⟩, ⟨467, true, (184559/1000000)⟩, ⟨268, true, (23099/200000)⟩, ⟨126, true, (82589/500000)⟩, ⟨168, true, (37861/250000)⟩, ⟨478, true, (38907/200000)⟩, ⟨279, true, (109377/500000)⟩, ⟨189, true, (231079/1000000)⟩, ⟨129, true, (15533/125000)⟩, ⟨14, true, (45401/125000)⟩, ⟨248, true, (46383/250000)⟩, ⟨389, true, (182633/1000000)⟩, ⟨138, true, (174891/1000000)⟩, ⟨358, true, (57557/500000)⟩, ⟨269, true, (1133/6250)⟩, ⟨156, true, (380577/1000000)⟩, ⟨278, true, (416559/1000000)⟩, ⟨18, true, (430493/1000000)⟩, ⟨15, true, (23933/62500)⟩, ⟨48, true, (366789/1000000)⟩, ⟨249, true, (2292/3125)⟩, ⟨247, false, (271429/500000)⟩, ⟨17, true, (3077/15625)⟩, ⟨689, true, (62077/250000)⟩, ⟨568, true, (48381/200000)⟩, ⟨456, true, (234309/1000000)⟩, ⟨69, true, (106701/500000)⟩, ⟨16, true, (37239/200000)⟩, ⟨236, true, (132827/1000000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨249, false, (873493/1000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨123, false, (304553655497/500000000000)⟩, ⟨235, false, (702107/1000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨89, false, (433771/500000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨15, false, (76137611697/125000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨39, false, (193517015129/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨345, true, (85693/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538798962909/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 30, 32, 33, 34, 38, 39, 42, 44, 45, 46, 47, 48, 60, 61, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 99, [71, 18, 12, 59, 70, 28, 39], ⟨56, true, (19183/100000)⟩⟩, ⟨.polynomial 34, [62, 49, 54, 20, 12, 9, 39], ⟨178, true, (54523/250000)⟩⟩, ⟨.polynomial 35, [14, 50, 22, 54, 24, 51, 37], ⟨79, true, (92437/500000)⟩⟩, ⟨.polynomial 36, [60, 51, 18, 55, 59, 52, 38], ⟨379, true, (30599/250000)⟩⟩, ⟨.polynomial 89, [72, 70, 6], ⟨34, true, (72391/200000)⟩⟩, ⟨.polynomial 41, [35, 68, 12], ⟨18, true, (430639/1000000)⟩⟩, ⟨.polynomial 92, [37, 23, 9], ⟨239, true, (58107/125000)⟩⟩, ⟨.polynomial 93, [66, 12, 34], ⟨258, true, (563/1250)⟩⟩]
def state89 : List Endpoint := [⟨258, true, (563/1250)⟩, ⟨239, true, (58107/125000)⟩, ⟨18, true, (430639/1000000)⟩, ⟨34, true, (72391/200000)⟩, ⟨379, true, (30599/250000)⟩, ⟨79, true, (92437/500000)⟩, ⟨178, true, (54523/250000)⟩, ⟨56, true, (19183/100000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 48, [13, 25, 34], ⟨289, true, (545083/1000000)⟩⟩, ⟨.polynomial 51, [17, 61, 57], ⟨489, true, (76107/200000)⟩⟩, ⟨.polynomial 52, [61, 10, 8], ⟨158, true, (46301/100000)⟩⟩, ⟨.polynomial 57, [32], ⟨13, true, (23933/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [59, 15, 41, 80, 34, 68, 2], ⟨468, true, (36173/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 64, 38, 78, 8, 71, 70], ⟨347, true, (1567/6250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 64, 11, 79, 83, 73, 31], ⟨267, true, (53239/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 41, 44, 78, 87, 77, 8], ⟨236, true, (66431/500000)⟩⟩]
def state90 : List Endpoint := [⟨236, true, (66431/500000)⟩, ⟨267, true, (53239/500000)⟩, ⟨347, true, (1567/6250)⟩, ⟨468, true, (36173/200000)⟩, ⟨13, true, (23933/62500)⟩, ⟨158, true, (46301/100000)⟩, ⟨489, true, (76107/200000)⟩, ⟨289, true, (545083/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [57, 17, 75, 0, 86, 4, 37], ⟨16, true, (186267/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [57, 72, 23, 1, 9, 33, 6], ⟨568, true, (242191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 73, 24, 2, 27, 14, 67], ⟨679, true, (30043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 74, 25, 3, 10, 33, 29], ⟨689, true, (12427/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [44, 24, 5, 80, 43, 29], ⟨269, true, (36267/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [55, 69, 73, 29, 33, 15, 85], ⟨17, true, (197017/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [56, 70, 74, 30, 35, 60], ⟨247, false, (67849/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [57, 71, 75, 31, 46, 14], ⟨279, true, (109393/500000)⟩⟩]
def state91 : List Endpoint := [⟨279, true, (109393/500000)⟩, ⟨247, false, (67849/125000)⟩, ⟨17, true, (197017/1000000)⟩, ⟨269, true, (36267/200000)⟩, ⟨689, true, (12427/50000)⟩, ⟨679, true, (30043/250000)⟩, ⟨568, true, (242191/1000000)⟩, ⟨16, true, (186267/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨279, true, (109393/500000)⟩, ⟨247, false, (67849/125000)⟩, ⟨17, true, (197017/1000000)⟩, ⟨269, true, (36267/200000)⟩, ⟨689, true, (12427/50000)⟩, ⟨679, true, (30043/250000)⟩, ⟨568, true, (242191/1000000)⟩, ⟨16, true, (186267/1000000)⟩, ⟨236, true, (66431/500000)⟩, ⟨267, true, (53239/500000)⟩, ⟨347, true, (1567/6250)⟩, ⟨468, true, (36173/200000)⟩, ⟨13, true, (23933/62500)⟩, ⟨489, true, (76107/200000)⟩, ⟨379, true, (30599/250000)⟩, ⟨56, true, (19183/100000)⟩, ⟨346, true, (35191/200000)⟩, ⟨369, true, (150749/1000000)⟩, ⟨268, true, (23099/200000)⟩, ⟨168, true, (37861/250000)⟩, ⟨129, true, (15533/125000)⟩, ⟨145, true, (285661/1000000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨135, false, (414307/500000)⟩, ⟨349, false, (183357226446401/251000000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨234, false, (237932047142909/502000000000000)⟩, ⟨59, false, (304553655497/500000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (250207363271/500000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (92134310706771/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 23, 26, 27, 29, 31, 35, 56, 57, 58, 59, 60, 61, 63, 66, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 94, 95, 96] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 60, [9, 5], ⟨249, true, (1467/2000)⟩⟩, ⟨.polynomial 62, [48, 45, 12], ⟨48, true, (73373/200000)⟩⟩, ⟨.polynomial 63, [48, 4, 36], ⟨15, true, (383017/1000000)⟩⟩, ⟨.polynomial 100, [18, 47, 9], ⟨58, true, (527021/1000000)⟩⟩, ⟨.polynomial 64, [11, 48, 23], ⟨18, true, (430711/1000000)⟩⟩, ⟨.polynomial 68, [13, 8, 22], ⟨239, true, (232473/500000)⟩⟩, ⟨.polynomial 71, [24, 9, 10], ⟨289, true, (54537/100000)⟩⟩, ⟨.polynomial 2, [17, 21, 42], ⟨349, true, (116529/250000)⟩⟩]
def state92 : List Endpoint := [⟨349, true, (116529/250000)⟩, ⟨289, true, (54537/100000)⟩, ⟨239, true, (232473/500000)⟩, ⟨18, true, (430711/1000000)⟩, ⟨58, true, (527021/1000000)⟩, ⟨15, true, (383017/1000000)⟩, ⟨48, true, (73373/200000)⟩, ⟨249, true, (1467/2000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 4, [58, 28, 57, 7, 35], ⟨29, true, (61009/500000)⟩⟩, ⟨.polynomial 75, [51, 9, 8, 18, 10], ⟨269, true, (90687/500000)⟩⟩, ⟨.polynomial 10, [53, 2, 4, 49, 38], ⟨389, true, (5709/31250)⟩⟩, ⟨.polynomial 14, [23, 32, 8, 51, 36], ⟨14, true, (363323/1000000)⟩⟩, ⟨.polynomial 16, [3, 48, 57, 11, 42], ⟨129, true, (4971/40000)⟩⟩, ⟨.polynomial 18, [12, 44, 6, 48, 36], ⟨279, true, (43769/200000)⟩⟩, ⟨.polynomial 20, [45, 62, 27, 60, 49, 10, 43], ⟨478, true, (48653/250000)⟩⟩, ⟨.polynomial 85, [54, 5, 28, 23, 4, 57, 41], ⟨268, true, (57779/500000)⟩⟩]
def state93 : List Endpoint := [⟨268, true, (57779/500000)⟩, ⟨478, true, (48653/250000)⟩, ⟨279, true, (43769/200000)⟩, ⟨129, true, (4971/40000)⟩, ⟨14, true, (363323/1000000)⟩, ⟨389, true, (5709/31250)⟩, ⟨269, true, (90687/500000)⟩, ⟨29, true, (61009/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨268, true, (57779/500000)⟩, ⟨478, true, (48653/250000)⟩, ⟨279, true, (43769/200000)⟩, ⟨129, true, (4971/40000)⟩, ⟨14, true, (363323/1000000)⟩, ⟨269, true, (90687/500000)⟩, ⟨29, true, (61009/500000)⟩, ⟨18, true, (430711/1000000)⟩, ⟨15, true, (383017/1000000)⟩, ⟨48, true, (73373/200000)⟩, ⟨249, true, (1467/2000)⟩, ⟨689, true, (12427/50000)⟩, ⟨236, true, (66431/500000)⟩, ⟨346, true, (35191/200000)⟩, ⟨457, true, (99661/1000000)⟩, ⟨489, false, (272818978745273/502000000000000)⟩, ⟨148, false, (29305570660633/50200000000000)⟩, ⟨124, false, (423282573217121/502000000000000)⟩, ⟨49, false, (411417339607/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 6, 7, 11, 13, 14, 15, 20, 24, 32, 38, 39, 40, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 65, 66, 67] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 29, [24, 12, 3, 13, 10, 26, 17], ⟨369, true, (37699/250000)⟩⟩, ⟨.polynomial 32, [35, 22, 11, 33, 7, 15, 19], ⟨257, true, (25843/200000)⟩⟩, ⟨.polynomial 35, [6, 21, 9, 25, 11, 22, 18], ⟨79, true, (9247/50000)⟩⟩, ⟨.polynomial 40, [35, 0, 24], ⟨59, true, (18547/50000)⟩⟩, ⟨.polynomial 92, [16, 9, 3], ⟨239, true, (58129/125000)⟩⟩, ⟨.polynomial 45, [3, 7, 26], ⟨259, true, (22053/50000)⟩⟩, ⟨.polynomial 48, [6, 11, 17], ⟨289, true, (8523/15625)⟩⟩, ⟨.polynomial 57, [15], ⟨13, true, (383017/1000000)⟩⟩]
def state94 : List Endpoint := [⟨13, true, (383017/1000000)⟩, ⟨289, true, (8523/15625)⟩, ⟨259, true, (22053/50000)⟩, ⟨239, true, (58129/125000)⟩, ⟨59, true, (18547/50000)⟩, ⟨79, true, (9247/50000)⟩, ⟨257, true, (25843/200000)⟩, ⟨369, true, (37699/250000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [23, 27, 31, 9, 18, 1], ⟨279, true, (218863/1000000)⟩⟩]
def state95 : List Endpoint := [⟨279, true, (218863/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-383017/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-73373/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-18547/50000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-58129/125000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-1467/2000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-22053/50000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-218863/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (383017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((383017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (73373/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((73373/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (18547/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((18547/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (58129/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((58129/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (1467/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((1467/2000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (22053/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((22053/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (218863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((218863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((66343/500000),(398997/1000000)), ((31919/250000),(181753/500000)), ((592671/1000000),(414269/500000)), ((499551/1000000),(338882887/502000000)), ((568699/1000000),(414269/500000)), ((297483/500000),(26909/31250)), ((320171/1000000),(503399/1000000)), ((112843/500000),(416093/1000000)), ((173251/500000),(7169/12500)), ((158269/250000),(211323/250000)), ((101311/125000),1), ((66343/500000),(308201/1000000)), ((31919/250000),(193739/500000)), ((840821/1000000),1)]

def box0 : Box := [((66229/500000),(50663/125000)), ((126507/1000000),(181791/500000)), ((591539/1000000),(414307/500000)), ((499323/1000000),(338882887/502000000)), ((277041/500000),(414307/500000)), ((74337/125000),(433771/500000)), ((6247/20000),(7909/15625)), ((112729/500000),(428453/1000000)), ((320519/1000000),(594901/1000000)), ((306617/500000),(433771/500000)), ((78611/100000),1), ((66229/500000),(308201/1000000)), ((126507/1000000),(401039/1000000)), ((412729/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(50663/125000)⟩, ⟨0,5,true,(74337/125000)⟩, ⟨1,3,true,(499323/1000000)⟩, ⟨1,11,false,(308201/1000000)⟩, ⟨2,4,true,(277041/500000)⟩, ⟨2,12,false,(401039/1000000)⟩, ⟨3,1,false,(181791/500000)⟩, ⟨3,2,true,(591539/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((66229/500000),(50663/125000)), ((126507/1000000),(181791/500000)), ((591539/1000000),(414307/500000)), ((499323/1000000),(338882887/502000000)), ((567567/1000000),(414307/500000)), ((74337/125000),(861277/1000000)), ((6247/20000),(31483/62500)), ((112729/500000),(424379/1000000)), ((320519/1000000),(594901/1000000)), ((306617/500000),(855663/1000000)), ((809449/1000000),1), ((66229/500000),(308201/1000000)), ((126507/1000000),(193777/500000)), ((839731/1000000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(839731/1000000)⟩, ⟨5,4,true,(567567/1000000)⟩, ⟨5,12,false,(193777/500000)⟩, ⟨6,10,true,(809449/1000000)⟩, ⟨7,5,false,(861277/1000000)⟩, ⟨8,6,false,(31483/62500)⟩, ⟨8,7,false,(424379/1000000)⟩, ⟨9,9,false,(855663/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((26533/200000),(50663/125000)), ((127639/1000000),(181791/500000)), ((591539/1000000),(414307/500000)), ((499323/1000000),(338882887/502000000)), ((567567/1000000),(414307/500000)), ((74337/125000),(861277/1000000)), ((318947/1000000),(31483/62500)), ((112729/500000),(424379/1000000)), ((34537/100000),(116711/200000)), ((315479/500000),(855663/1000000)), ((809449/1000000),1), ((66229/500000),(308201/1000000)), ((127603/1000000),(193777/500000)), ((839731/1000000),1)]
def cutGroup2 : List Cut := [⟨10,8,true,(34537/100000)⟩, ⟨11,9,true,(315479/500000)⟩, ⟨12,8,false,(116711/200000)⟩, ⟨13,6,true,(318947/1000000)⟩, ⟨14,12,true,(127603/1000000)⟩, ⟨15,1,true,(127603/1000000)⟩, ⟨16,0,true,(26533/200000)⟩, ⟨17,1,true,(127639/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((26533/200000),(399039/1000000)), ((127639/1000000),(181791/500000)), ((592671/1000000),(414269/500000)), ((499323/1000000),(338882887/502000000)), ((568699/1000000),(414307/500000)), ((594903/1000000),(861277/1000000)), ((318947/1000000),(31483/62500)), ((112729/500000),(424379/1000000)), ((34537/100000),(116711/200000)), ((315479/500000),(855663/1000000)), ((809449/1000000),1), ((2073/15625),(308201/1000000)), ((127639/1000000),(193777/500000)), ((840821/1000000),1)]
def cutGroup3 : List Cut := [⟨0,0,false,(399039/1000000)⟩, ⟨0,5,true,(594903/1000000)⟩, ⟨18,12,true,(127639/1000000)⟩, ⟨19,11,true,(2073/15625)⟩, ⟨3,2,true,(592671/1000000)⟩, ⟨4,13,true,(840821/1000000)⟩, ⟨5,4,true,(568699/1000000)⟩, ⟨6,2,false,(414269/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26533/200000),(399039/1000000)), ((127639/1000000),(181791/500000)), ((592671/1000000),(414269/500000)), ((499323/1000000),(338882887/502000000)), ((568699/1000000),(414307/500000)), ((594903/1000000),(861277/1000000)), ((318947/1000000),(503671/1000000)), ((225667/1000000),(208741/500000)), ((173251/500000),(57527/100000)), ((316063/500000),(211763/250000)), ((101311/125000),1), ((2073/15625),(308201/1000000)), ((127639/1000000),(193777/500000)), ((840821/1000000),1)]
def cutGroup4 : List Cut := [⟨6,10,true,(101311/125000)⟩, ⟨8,6,false,(503671/1000000)⟩, ⟨8,7,false,(208741/500000)⟩, ⟨9,9,false,(211763/250000)⟩, ⟨10,8,true,(173251/500000)⟩, ⟨11,9,true,(316063/500000)⟩, ⟨12,8,false,(57527/100000)⟩, ⟨20,7,true,(225667/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66343/500000),(398997/1000000)), ((127639/1000000),(181753/500000)), ((592671/1000000),(414269/500000)), ((499551/1000000),(338882887/502000000)), ((568699/1000000),(414269/500000)), ((297483/500000),(861277/1000000)), ((320171/1000000),(503671/1000000)), ((225667/1000000),(208741/500000)), ((173251/500000),(57527/100000)), ((316063/500000),(211763/250000)), ((101311/125000),1), ((66343/500000),(308201/1000000)), ((127639/1000000),(193777/500000)), ((840821/1000000),1)]
def cutGroup5 : List Cut := [⟨13,6,true,(320171/1000000)⟩, ⟨21,4,false,(414269/500000)⟩, ⟨22,0,true,(66343/500000)⟩, ⟨23,11,true,(66343/500000)⟩, ⟨0,0,false,(398997/1000000)⟩, ⟨0,5,true,(297483/500000)⟩, ⟨1,3,true,(499551/1000000)⟩, ⟨3,1,false,(181753/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66343/500000),(398997/1000000)), ((127639/1000000),(181753/500000)), ((592671/1000000),(414269/500000)), ((499551/1000000),(338882887/502000000)), ((568699/1000000),(414269/500000)), ((297483/500000),(26909/31250)), ((320171/1000000),(503399/1000000)), ((112843/500000),(416093/1000000)), ((173251/500000),(7169/12500)), ((158269/250000),(211323/250000)), ((101311/125000),1), ((66343/500000),(308201/1000000)), ((127639/1000000),(193739/500000)), ((840821/1000000),1)]
def cutGroup6 : List Cut := [⟨5,12,false,(193739/500000)⟩, ⟨7,5,false,(26909/31250)⟩, ⟨8,6,false,(503399/1000000)⟩, ⟨8,7,false,(416093/1000000)⟩, ⟨9,9,false,(211323/250000)⟩, ⟨11,9,true,(158269/250000)⟩, ⟨12,8,false,(7169/12500)⟩, ⟨20,7,true,(112843/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨14,12,true,(31919/250000)⟩, ⟨15,1,true,(31919/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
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
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_bounds p hbox hs hstate95


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-276985093503/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-475319873583/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-116910313539/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-13823701009/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((15374476949/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-6306964360881/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-52755660323/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-38302904709/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-109123525909/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-26168236883/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-110297442173/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-186356764323/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-16612685909/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1370888589/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((18217774363/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-23946768531/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor5 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[0]), ((-66343/500000),[])]
def factor16 : Polynomial := [(1,[1]), ((-31919/250000),[])]
def factor17 : Polynomial := [(-1,[3]), ((338882887/502000000),[])]
def factor18 : Polynomial := [(1,[4]), ((-568699/1000000),[])]
def factor19 : Polynomial := [(-1,[5]), ((26909/31250),[])]
def factor20 : Polynomial := [(-1,[7]), ((416093/1000000),[])]
def factor21 : Polynomial := [(-1,[8]), ((7169/12500),[])]
def factor22 : Polynomial := [(1,[11]), ((-66343/500000),[])]
def factor23 : Polynomial := [(1,[12]), ((-31919/250000),[])]
def factor24 : Polynomial := [(-1,[2]), ((414269/500000),[])]
def factor25 : Polynomial := [(1,[2]), ((-592671/1000000),[])]
def factor26 : Polynomial := [(1,[7]), ((-112843/500000),[])]
def factor27 : Polynomial := [(1,[3]), ((-499551/1000000),[])]
def factor28 : Polynomial := [(1,[6]), ((-320171/1000000),[])]
def factor29 : Polynomial := [(-1,[6]), ((503399/1000000),[])]
def factor30 : Polynomial := [(1,[8]), ((-173251/500000),[])]
def factor31 : Polynomial := [(-1,[10]), (1,[])]
def factor32 : Polynomial := [(-1,[4]), ((414269/500000),[])]
def factor33 : Polynomial := [(1,[5]), ((-297483/500000),[])]
def factor34 : Polynomial := [(1,[9]), ((-158269/250000),[])]
def factor35 : Polynomial := [(-1,[13]), (1,[])]
def factor36 : Polynomial := [(-1,[9]), ((211323/250000),[])]
def factor37 : Polynomial := [(-1,[12]), ((193739/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(32,[15, 16]), (58,[16, 17]), (31,[15, 18]), (27,[16, 19]), (6,[16, 20]), (31,[15, 21]), (7,[16, 22]), (6,[15, 23]), (40,[24, 17]), (33,[25, 26]), (47,[24, 22]), (25,[27, 28]), (29,[17, 29]), (60,[17, 30]), (40,[27, 31]), (100,[27, 23]), (27,[32, 33]), (57,[18, 26]), (9,[19, 30]), (6,[19, 23]), (55,[30, 22]), (55,[34, 31]), (45,[21, 35]), (45,[36, 23]), (55,[31, 35]), (55,[22, 37]), (7,[0]), (6,[1]), (27,[2]), (33,[3, 19]), (3,[4, 32]), (5,[5]), (31,[6]), (54,[7]), (60,[8]), (40,[9]), (33,[10]), (40,[11]), (100,[12]), (31,[13]), (55,[14])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (66343/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31919/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (338882887/502000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (568699/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (26909/31250) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (416093/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (7169/12500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (66343/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31919/250000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (414269/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (592671/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (112843/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (499551/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (320171/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (503399/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (173251/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (414269/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (297483/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (158269/250000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (211323/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (193739/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(338882887/502000000),true⟩)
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
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmml
