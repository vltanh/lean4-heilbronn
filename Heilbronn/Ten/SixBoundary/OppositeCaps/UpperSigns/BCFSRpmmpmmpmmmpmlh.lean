module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmmmpml

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmmpmlh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmlh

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

open UpperSigns.BC_FS (base)

def splitBox : Box := [((63131/500000),(100731/250000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((4893/10000),(795773/1000000)), ((625161/1000000),(861093/1000000)), ((298147/500000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((749529/2000000),(530267/1000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((801457/1000000),1), ((63131/500000),(420973/1000000)), ((124563/1000000),(106693/250000)), ((42073/50000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-251950024869/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52770234957/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((19545409453/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-23557669719/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5186796373/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((43933607059/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-31642331911/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-126227601053/800000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-189551774719/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-23633461721/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-91615175097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79990625701/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1068647981/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-8285774171/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨156, false, (1028441960587/2000000000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨456, false, (726454139769/2000000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨359, false, (73653/100000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨134, false, (412335418933/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨235, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨48, false, (669511/1000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨25, false, (260443577863/500000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76879627543/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (208532998307/1000000000000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨289, true, (744487843597/2000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (199155737751/2000000000000)⟩, ⟨126, true, (126227601053/800000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (105766645953/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (500467259061/4000000000000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (446489857143/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨36, true, (251950024869/2000000000000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (16638914123/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((16638914123/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (92100940563/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((92100940563/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (50527954061/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50527954061/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1028441960587/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1028441960587/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (78332817821/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((78332817821/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (993302114701/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((993302114701/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (56171005421/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((56171005421/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (726454139769/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((726454139769/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (247918892221/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((247918892221/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (301054996813/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((301054996813/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (73653/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((73653/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (861093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((861093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (386600686127/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((386600686127/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (412335418933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((412335418933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (408288863839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((408288863839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (431631970039/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((431631970039/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (73653/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((73653/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (73653/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((73653/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (436869/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((436869/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (149321/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((149321/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (32176712457/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((32176712457/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (128579267853/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((128579267853/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (414258448803/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((414258448803/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (669511/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((669511/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (403127380949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((403127380949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (861093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((861093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (741203523957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((741203523957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (86996355773/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((86996355773/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (260443577863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((260443577863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1034726934437/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1034726934437/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (76879627543/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-76879627543/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (208532998307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-208532998307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (252081107779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-252081107779/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (138907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-138907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (744487843597/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-744487843597/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (199155737751/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-199155737751/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (126227601053/800000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-126227601053/800000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (105766645953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-105766645953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (565125952339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-565125952339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (500467259061/4000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-500467259061/4000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (3267100137/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-3267100137/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (446489857143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-446489857143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (258796476043/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-258796476043/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (251950024869/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-251950024869/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (625161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-625161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (-1,[678, 459]), (1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 78, 51], ⟨37, true, (12479/40000)⟩⟩, ⟨.polynomial 1, [60, 50, 43], ⟨349, true, (98633/250000)⟩⟩, ⟨.polynomial 2, [13, 56, 42], ⟨357, false, (489093/1000000)⟩⟩, ⟨.polynomial 3, [93, 85, 91, 89, 33], ⟨13, true, (16143/100000)⟩⟩, ⟨.polynomial 4, [93, 69, 92, 74, 21], ⟨29, true, (106947/1000000)⟩⟩, ⟨.polynomial 5, [66, 58, 63, 62, 18], ⟨358, true, (62629/500000)⟩⟩, ⟨.polynomial 6, [66, 56, 4, 61, 15], ⟨346, true, (138809/1000000)⟩⟩, ⟨.polynomial 7, [65, 59, 5, 60, 20], ⟨389, true, (8247/50000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (8247/50000)⟩, ⟨346, true, (138809/1000000)⟩, ⟨358, true, (62629/500000)⟩, ⟨29, true, (106947/1000000)⟩, ⟨13, true, (16143/100000)⟩, ⟨357, false, (489093/1000000)⟩, ⟨349, true, (98633/250000)⟩, ⟨37, true, (12479/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 58, 64, 63, 17], ⟨356, true, (75143/500000)⟩⟩, ⟨.polynomial 9, [85, 50, 79, 67, 21], ⟨248, true, (71209/500000)⟩⟩, ⟨.polynomial 10, [83, 51, 0, 53, 26], ⟨148, true, (56373/250000)⟩⟩, ⟨.polynomial 11, [97, 51, 92, 68, 34], ⟨357, true, (95413/500000)⟩⟩, ⟨.polynomial 12, [93, 51, 92, 52, 35], ⟨578, true, (60097/500000)⟩⟩, ⟨.polynomial 13, [12, 53, 94, 67, 10], ⟨17, true, (28093/250000)⟩⟩, ⟨.polynomial 14, [9, 57, 93, 84, 38], ⟨129, true, (56957/500000)⟩⟩, ⟨.polynomial 15, [85, 47, 77, 57, 19], ⟨279, true, (39559/250000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (39559/250000)⟩, ⟨129, true, (56957/500000)⟩, ⟨17, true, (28093/250000)⟩, ⟨578, true, (60097/500000)⟩, ⟨357, true, (95413/500000)⟩, ⟨148, true, (56373/250000)⟩, ⟨248, true, (71209/500000)⟩, ⟨356, true, (75143/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 100, 57, 97, 58, 96, 38], ⟨478, true, (142243/1000000)⟩⟩, ⟨.polynomial 17, [72, 84, 67, 86, 69, 85, 36], ⟨169, true, (123877/1000000)⟩⟩, ⟨.polynomial 18, [62, 10, 52, 76, 60, 71, 24], ⟨378, true, (111123/1000000)⟩⟩, ⟨.polynomial 19, [91, 68, 83, 17, 90, 69, 37], ⟨467, true, (24197/250000)⟩⟩, ⟨.polynomial 20, [75, 61, 2, 78, 70, 9, 29], ⟨468, true, (19411/200000)⟩⟩, ⟨.polynomial 21, [2, 59, 53, 78, 13, 61, 23], ⟨379, true, (111591/1000000)⟩⟩, ⟨.polynomial 22, [95, 55, 65, 86, 7, 2, 38], ⟨167, true, (25567/250000)⟩⟩, ⟨.polynomial 23, [84, 0, 71, 74, 83, 60, 34], ⟨467, true, (2527/25000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (2527/25000)⟩, ⟨167, true, (25567/250000)⟩, ⟨379, true, (111591/1000000)⟩, ⟨468, true, (19411/200000)⟩, ⟨467, true, (24197/250000)⟩, ⟨378, true, (111123/1000000)⟩, ⟨169, true, (123877/1000000)⟩, ⟨478, true, (142243/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [110, 58, 106, 2, 20, 60, 35], ⟨79, true, (121109/1000000)⟩⟩, ⟨.polynomial 25, [82, 57, 78, 61, 19, 59, 27], ⟨379, true, (63169/500000)⟩⟩, ⟨.polynomial 26, [111, 109, 19], ⟨34, true, (44723/125000)⟩⟩, ⟨.polynomial 27, [110, 104, 6], ⟨48, true, (56611/200000)⟩⟩, ⟨.polynomial 28, [109, 14, 68], ⟨15, true, (74593/250000)⟩⟩, ⟨.polynomial 29, [45, 13, 71], ⟨247, false, (624201/1000000)⟩⟩, ⟨.polynomial 30, [18, 4, 66], ⟨359, true, (102541/250000)⟩⟩, ⟨.polynomial 31, [86, 81, 13], ⟨139, true, (309877/1000000)⟩⟩]
def state3 : List Endpoint := [⟨139, true, (309877/1000000)⟩, ⟨359, true, (102541/250000)⟩, ⟨247, false, (624201/1000000)⟩, ⟨15, true, (74593/250000)⟩, ⟨48, true, (56611/200000)⟩, ⟨34, true, (44723/125000)⟩, ⟨379, true, (63169/500000)⟩, ⟨79, true, (121109/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨139, true, (309877/1000000)⟩, ⟨359, true, (102541/250000)⟩, ⟨247, false, (624201/1000000)⟩, ⟨15, true, (74593/250000)⟩, ⟨48, true, (56611/200000)⟩, ⟨34, true, (44723/125000)⟩, ⟨379, true, (63169/500000)⟩, ⟨79, true, (121109/1000000)⟩, ⟨467, true, (2527/25000)⟩, ⟨478, true, (142243/1000000)⟩, ⟨279, true, (39559/250000)⟩, ⟨129, true, (56957/500000)⟩, ⟨17, true, (28093/250000)⟩, ⟨578, true, (60097/500000)⟩, ⟨357, true, (95413/500000)⟩, ⟨356, true, (75143/500000)⟩, ⟨346, true, (138809/1000000)⟩, ⟨358, true, (62629/500000)⟩, ⟨37, true, (12479/40000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨156, false, (1028441960587/2000000000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨456, false, (726454139769/2000000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨359, false, (73653/100000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨235, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨48, false, (669511/1000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (76879627543/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (126227601053/800000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (500467259061/4000000000000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨36, true, (251950024869/2000000000000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 23, 25, 26, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 85, 87, 89, 90, 92, 93, 95, 98, 100, 102, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 56, 50], ⟨469, true, (7177/25000)⟩⟩, ⟨.polynomial 33, [10, 57, 50], ⟨489, true, (328243/1000000)⟩⟩, ⟨.polynomial 34, [15, 55, 51], ⟨589, true, (153097/500000)⟩⟩, ⟨.polynomial 35, [91, 5], ⟨27, true, (108763/1000000)⟩⟩, ⟨.polynomial 36, [3, 29], ⟨146, true, (6439/40000)⟩⟩, ⟨.polynomial 37, [3, 29], ⟨468, true, (33777/200000)⟩⟩, ⟨.polynomial 38, [68, 28], ⟨456, true, (138757/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨13, true, (74593/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (74593/250000)⟩, ⟨456, true, (138757/1000000)⟩, ⟨468, true, (33777/200000)⟩, ⟨146, true, (6439/40000)⟩, ⟨27, true, (108763/1000000)⟩, ⟨589, true, (153097/500000)⟩, ⟨489, true, (328243/1000000)⟩, ⟨469, true, (7177/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [70], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 41, [75], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 26, 92, 94, 91, 24, 71], ⟨567, true, (52637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [57, 27, 93, 95, 91, 11, 68], ⟨169, true, (9489/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [53, 67, 24, 93, 98, 84, 83], ⟨267, true, (102371/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 68, 25, 94, 18, 82, 81], ⟨347, true, (111703/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [54, 67, 21, 95, 18, 74, 12], ⟨478, true, (154461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 30, 87, 92, 102, 7, 18], ⟨16, true, (153819/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (153819/1000000)⟩, ⟨478, true, (154461/1000000)⟩, ⟨347, true, (111703/500000)⟩, ⟨267, true, (102371/1000000)⟩, ⟨169, true, (9489/62500)⟩, ⟨567, true, (52637/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 31, 88, 93, 12, 34, 97], ⟨67, true, (24773/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 12, 88, 91, 93, 84, 81], ⟨368, true, (113037/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [51, 70, 88, 89, 91, 75, 16], ⟨469, true, (335779/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [52, 71, 89, 90, 29, 70, 68], ⟨679, true, (100429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 15, 85, 36, 109, 108, 107], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 74, 27, 35, 13, 24, 101], ⟨17, true, (154159/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 10, 85, 87, 88, 23], ⟨356, true, (34109/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [51, 11, 86, 88, 40, 77, 20], ⟨568, true, (19323/100000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (19323/100000)⟩, ⟨356, true, (34109/200000)⟩, ⟨17, true, (154159/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (100429/1000000)⟩, ⟨469, true, (335779/1000000)⟩, ⟨368, true, (113037/1000000)⟩, ⟨67, true, (24773/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 79, 82, 85, 29, 109, 16], ⟨37, true, (46351/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 80, 83, 86, 19, 1, 77], ⟨678, true, (7877/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [51, 77, 82, 84, 17, 54], ⟨137, false, (547179/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [50, 76, 83, 12, 70, 65], ⟨78, false, (713763/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [48, 8, 81, 17, 88, 22, 26], ⟨478, true, (162103/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 78, 82, 42, 95, 93, 29], ⟨137, true, (68513/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 79, 83, 43, 7, 12, 93], ⟨367, true, (21327/200000)⟩⟩, ⟨.polynomial 42, [104, 79], ⟨49, true, (415773/1000000)⟩⟩]
def state7 : List Endpoint := [⟨49, true, (415773/1000000)⟩, ⟨367, true, (21327/200000)⟩, ⟨137, true, (68513/200000)⟩, ⟨478, true, (162103/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨678, true, (7877/62500)⟩, ⟨37, true, (46351/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨49, true, (415773/1000000)⟩, ⟨367, true, (21327/200000)⟩, ⟨137, true, (68513/200000)⟩, ⟨478, true, (162103/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨678, true, (7877/62500)⟩, ⟨37, true, (46351/125000)⟩, ⟨356, true, (34109/200000)⟩, ⟨17, true, (154159/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (100429/1000000)⟩, ⟨469, true, (335779/1000000)⟩, ⟨368, true, (113037/1000000)⟩, ⟨67, true, (24773/200000)⟩, ⟨16, true, (153819/1000000)⟩, ⟨347, true, (111703/500000)⟩, ⟨267, true, (102371/1000000)⟩, ⟨169, true, (9489/62500)⟩, ⟨567, true, (52637/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (74593/250000)⟩, ⟨456, true, (138757/1000000)⟩, ⟨468, true, (33777/200000)⟩, ⟨359, true, (102541/250000)⟩, ⟨379, true, (63169/500000)⟩, ⟨129, true, (56957/500000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨456, false, (726454139769/2000000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (500467259061/4000000000000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 38, 43, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 119, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [17, 11], ⟨249, true, (14193/20000)⟩⟩, ⟨.polynomial 44, [2, 20], ⟨135, true, (718759/1000000)⟩⟩, ⟨.polynomial 45, [12, 82, 74], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 46, [83, 80, 27], ⟨48, true, (70977/200000)⟩⟩, ⟨.polynomial 47, [83, 13, 62], ⟨15, true, (340159/1000000)⟩⟩, ⟨.polynomial 48, [20, 82, 61], ⟨18, true, (339819/1000000)⟩⟩, ⟨.polynomial 49, [20, 83, 12], ⟨78, true, (342897/1000000)⟩⟩, ⟨.polynomial 50, [79, 78, 30], ⟨245, true, (324757/1000000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (324757/1000000)⟩, ⟨78, true, (342897/1000000)⟩, ⟨18, true, (339819/1000000)⟩, ⟨15, true, (340159/1000000)⟩, ⟨48, true, (70977/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718759/1000000)⟩, ⟨249, true, (14193/20000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [24, 34, 67], ⟨349, true, (55343/125000)⟩⟩, ⟨.polynomial 51, [76, 22, 65], ⟨138, true, (299037/1000000)⟩⟩, ⟨.polynomial 52, [77, 76, 28], ⟨139, true, (10557/31250)⟩⟩, ⟨.polynomial 53, [14, 70, 65], ⟨489, true, (348103/1000000)⟩⟩, ⟨.polynomial 54, [31, 69, 23], ⟨569, true, (298703/1000000)⟩⟩, ⟨.polynomial 4, [10, 40, 96, 12, 55], ⟨29, true, (7277/62500)⟩⟩, ⟨.polynomial 55, [96, 81, 36, 22, 51], ⟨36, true, (126613/1000000)⟩⟩, ⟨.polynomial 5, [85, 5, 83, 13, 36], ⟨358, true, (150323/1000000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (150323/1000000)⟩, ⟨36, true, (126613/1000000)⟩, ⟨29, true, (7277/62500)⟩, ⟨569, true, (298703/1000000)⟩, ⟨489, true, (348103/1000000)⟩, ⟨139, true, (10557/31250)⟩, ⟨138, true, (299037/1000000)⟩, ⟨349, true, (55343/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [84, 5, 7, 6, 37], ⟨389, true, (56801/250000)⟩⟩, ⟨.polynomial 8, [15, 83, 42, 84, 53], ⟨356, true, (174369/1000000)⟩⟩, ⟨.polynomial 9, [94, 6, 17, 86, 56], ⟨248, true, (1589/10000)⟩⟩, ⟨.polynomial 10, [92, 7, 0, 79, 60], ⟨148, true, (137677/500000)⟩⟩, ⟨.polynomial 11, [102, 78, 99, 18, 67], ⟨357, true, (24301/125000)⟩⟩, ⟨.polynomial 56, [43, 79, 16, 23, 58], ⟨17, true, (41887/250000)⟩⟩, ⟨.polynomial 57, [94, 9, 93, 34, 56], ⟨269, true, (162451/1000000)⟩⟩, ⟨.polynomial 14, [9, 83, 101, 22, 71], ⟨129, true, (23773/200000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (23773/200000)⟩, ⟨269, true, (162451/1000000)⟩, ⟨17, true, (41887/250000)⟩, ⟨357, true, (24301/125000)⟩, ⟨148, true, (137677/500000)⟩, ⟨248, true, (1589/10000)⟩, ⟨356, true, (174369/1000000)⟩, ⟨389, true, (56801/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [23, 35, 1, 83, 56], ⟨279, true, (173919/1000000)⟩⟩, ⟨.polynomial 59, [95, 3, 90, 32, 94, 104, 62], ⟨47, true, (100811/500000)⟩⟩, ⟨.polynomial 60, [24, 36, 21, 101, 48, 97, 76], ⟨126, true, (89651/500000)⟩⟩, ⟨.polynomial 61, [90, 102, 11, 99, 95, 98, 47], ⟨268, true, (13997/125000)⟩⟩, ⟨.polynomial 62, [109, 95, 51, 50, 108, 26, 49], ⟨56, true, (91757/500000)⟩⟩, ⟨.polynomial 63, [110, 19, 92, 51, 25, 27, 50], ⟨58, true, (124901/250000)⟩⟩, ⟨.polynomial 64, [110, 19, 42, 52, 30, 97, 51], ⟨69, true, (738/3125)⟩⟩, ⟨.polynomial 65, [12, 97, 19, 106, 30, 44, 70], ⟨346, true, (158261/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (158261/1000000)⟩, ⟨69, true, (738/3125)⟩, ⟨58, true, (124901/250000)⟩, ⟨56, true, (91757/500000)⟩, ⟨268, true, (13997/125000)⟩, ⟨126, true, (89651/500000)⟩, ⟨47, true, (100811/500000)⟩, ⟨279, true, (173919/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [24, 98, 103, 23, 104, 57, 75], ⟨456, true, (148701/1000000)⟩⟩, ⟨.polynomial 67, [31, 113, 28, 1, 55, 0, 83], ⟨146, true, (191671/1000000)⟩⟩, ⟨.polynomial 68, [113, 22, 27, 96, 4, 93, 82], ⟨578, true, (133643/1000000)⟩⟩, ⟨.polynomial 69, [103, 90, 23, 37, 18, 96, 73], ⟨178, true, (9637/50000)⟩⟩, ⟨.polynomial 70, [106, 92, 101, 49, 34, 60, 57], ⟨568, true, (115009/500000)⟩⟩, ⟨.polynomial 71, [17, 103, 27, 49, 105, 55, 58], ⟨689, true, (97183/500000)⟩⟩, ⟨.polynomial 24, [120, 93, 33, 64, 60, 95, 75], ⟨79, true, (149651/1000000)⟩⟩, ⟨.polynomial 25, [37, 93, 29, 96, 23, 94, 69], ⟨379, true, (67187/500000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (67187/500000)⟩, ⟨79, true, (149651/1000000)⟩, ⟨689, true, (97183/500000)⟩, ⟨568, true, (115009/500000)⟩, ⟨178, true, (9637/50000)⟩, ⟨578, true, (133643/1000000)⟩, ⟨146, true, (191671/1000000)⟩, ⟨456, true, (148701/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨379, true, (67187/500000)⟩, ⟨79, true, (149651/1000000)⟩, ⟨689, true, (97183/500000)⟩, ⟨568, true, (115009/500000)⟩, ⟨178, true, (9637/50000)⟩, ⟨578, true, (133643/1000000)⟩, ⟨146, true, (191671/1000000)⟩, ⟨456, true, (148701/1000000)⟩, ⟨346, true, (158261/1000000)⟩, ⟨69, true, (738/3125)⟩, ⟨56, true, (91757/500000)⟩, ⟨268, true, (13997/125000)⟩, ⟨126, true, (89651/500000)⟩, ⟨47, true, (100811/500000)⟩, ⟨279, true, (173919/1000000)⟩, ⟨129, true, (23773/200000)⟩, ⟨17, true, (41887/250000)⟩, ⟨357, true, (24301/125000)⟩, ⟨356, true, (174369/1000000)⟩, ⟨389, true, (56801/250000)⟩, ⟨36, true, (126613/1000000)⟩, ⟨489, true, (348103/1000000)⟩, ⟨139, true, (10557/31250)⟩, ⟨138, true, (299037/1000000)⟩, ⟨18, true, (339819/1000000)⟩, ⟨48, true, (70977/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718759/1000000)⟩, ⟨249, true, (14193/20000)⟩, ⟨137, true, (68513/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (335779/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (500467259061/4000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 25, 28, 29, 30, 34, 36, 37, 38, 39, 42, 44, 45, 50, 52, 61, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [20, 84, 8], ⟨34, true, (188937/500000)⟩⟩, ⟨.polynomial 72, [14, 2, 65], ⟨49, true, (444273/1000000)⟩⟩, ⟨.polynomial 28, [85, 18, 65], ⟨15, true, (88387/250000)⟩⟩, ⟨.polynomial 73, [13, 84, 6], ⟨58, true, (126633/250000)⟩⟩, ⟨.polynomial 74, [85, 13, 6], ⟨89, true, (261763/500000)⟩⟩, ⟨.polynomial 75, [82, 81, 12], ⟨245, true, (334701/1000000)⟩⟩, ⟨.polynomial 30, [23, 6, 68], ⟨359, true, (210891/500000)⟩⟩, ⟨.polynomial 76, [70, 12, 11], ⟨158, true, (419383/1000000)⟩⟩]
def state13 : List Endpoint := [⟨158, true, (419383/1000000)⟩, ⟨359, true, (210891/500000)⟩, ⟨245, true, (334701/1000000)⟩, ⟨89, true, (261763/500000)⟩, ⟨58, true, (126633/250000)⟩, ⟨15, true, (88387/250000)⟩, ⟨49, true, (444273/1000000)⟩, ⟨34, true, (188937/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [33, 66], ⟨248, true, (10963/62500)⟩⟩, ⟨.polynomial 37, [30, 48], ⟨468, true, (5597/31250)⟩⟩, ⟨.polynomial 39, [7], ⟨13, true, (88387/250000)⟩⟩, ⟨.polynomial 41, [38], ⟨345, false, (281241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 20, 96, 32, 9, 39, 82], ⟨156, true, (175047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 21, 97, 33, 96, 30, 82], ⟨567, true, (105723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [70, 22, 98, 34, 96, 36, 79], ⟨169, true, (155491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 78, 31, 98, 47, 91, 27], ⟨267, true, (54477/500000)⟩⟩]
def state14 : List Endpoint := [⟨267, true, (54477/500000)⟩, ⟨169, true, (155491/1000000)⟩, ⟨567, true, (105723/1000000)⟩, ⟨156, true, (175047/500000)⟩, ⟨345, false, (281241/1000000)⟩, ⟨13, true, (88387/250000)⟩, ⟨468, true, (5597/31250)⟩, ⟨248, true, (10963/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [68, 79, 32, 99, 15, 91, 90], ⟨347, true, (28289/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 80, 33, 100, 13, 9], ⟨578, true, (6697/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [69, 80, 19, 101, 102, 25, 51], ⟨467, true, (70519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 25, 31, 96, 98, 92, 42], ⟨368, true, (28799/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [65, 81, 31, 32, 48, 85, 41], ⟨469, true, (17161/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [66, 82, 32, 33, 35, 81, 80], ⟨679, true, (20443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 28, 94, 30, 109, 48, 108], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [66, 10, 95, 41, 11, 64], ⟨456, false, (177519/500000)⟩⟩]
def state15 : List Endpoint := [⟨456, false, (177519/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (20443/200000)⟩, ⟨469, true, (17161/50000)⟩, ⟨368, true, (28799/250000)⟩, ⟨467, true, (70519/500000)⟩, ⟨578, true, (6697/50000)⟩, ⟨347, true, (28289/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [67, 87, 53, 41, 13, 21], ⟨17, true, (89417/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [68, 88, 54, 42, 13, 59], ⟨347, false, (468183/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 11, 97, 98, 53, 19], ⟨356, true, (44041/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 90, 93, 96, 26, 112, 16], ⟨37, true, (204527/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 88, 92, 94, 53, 52, 23], ⟨78, true, (95239/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [69, 89, 93, 95, 102, 52, 48], ⟨378, true, (32683/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [66, 8, 92, 16, 98, 20, 51], ⟨478, true, (33791/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 90, 93, 13, 58, 54, 53], ⟨137, true, (365491/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (365491/1000000)⟩, ⟨478, true, (33791/200000)⟩, ⟨378, true, (32683/200000)⟩, ⟨78, true, (95239/250000)⟩, ⟨37, true, (204527/500000)⟩, ⟨356, true, (44041/250000)⟩, ⟨347, false, (468183/1000000)⟩, ⟨17, true, (89417/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨137, true, (365491/1000000)⟩, ⟨478, true, (33791/200000)⟩, ⟨378, true, (32683/200000)⟩, ⟨78, true, (95239/250000)⟩, ⟨37, true, (204527/500000)⟩, ⟨356, true, (44041/250000)⟩, ⟨347, false, (468183/1000000)⟩, ⟨17, true, (89417/500000)⟩, ⟨456, false, (177519/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (20443/200000)⟩, ⟨469, true, (17161/50000)⟩, ⟨368, true, (28799/250000)⟩, ⟨467, true, (70519/500000)⟩, ⟨578, true, (6697/50000)⟩, ⟨347, true, (28289/125000)⟩, ⟨267, true, (54477/500000)⟩, ⟨169, true, (155491/1000000)⟩, ⟨567, true, (105723/1000000)⟩, ⟨156, true, (175047/500000)⟩, ⟨345, false, (281241/1000000)⟩, ⟨13, true, (88387/250000)⟩, ⟨468, true, (5597/31250)⟩, ⟨248, true, (10963/62500)⟩, ⟨359, true, (210891/500000)⟩, ⟨245, true, (334701/1000000)⟩, ⟨49, true, (444273/1000000)⟩, ⟨379, true, (67187/500000)⟩, ⟨689, true, (97183/500000)⟩, ⟨129, true, (23773/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (500467259061/4000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 32, 34, 47, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [33, 57, 59, 14, 5, 12, 68], ⟨367, true, (53861/500000)⟩⟩, ⟨.polynomial 43, [17, 11], ⟨249, true, (718019/1000000)⟩⟩, ⟨.polynomial 44, [1, 20], ⟨135, true, (144059/200000)⟩⟩, ⟨.polynomial 45, [12, 84, 77], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 46, [85, 82, 26], ⟨48, true, (22819/62500)⟩⟩, ⟨.polynomial 47, [85, 12, 65], ⟨15, true, (182417/500000)⟩⟩, ⟨.polynomial 78, [83, 22, 5], ⟨237, true, (10681/31250)⟩⟩, ⟨.polynomial 1, [22, 34, 68], ⟨349, true, (226843/500000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (226843/500000)⟩, ⟨237, true, (10681/31250)⟩, ⟨15, true, (182417/500000)⟩, ⟨48, true, (22819/62500)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (144059/200000)⟩, ⟨249, true, (718019/1000000)⟩, ⟨367, true, (53861/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [77, 20, 66], ⟨138, true, (75299/250000)⟩⟩, ⟨.polynomial 52, [78, 77, 26], ⟨139, true, (341491/1000000)⟩⟩, ⟨.polynomial 53, [11, 71, 67], ⟨489, true, (70991/200000)⟩⟩, ⟨.polynomial 54, [29, 70, 21], ⟨569, true, (150469/500000)⟩⟩, ⟨.polynomial 4, [8, 41, 95, 10, 57], ⟨29, true, (59749/500000)⟩⟩, ⟨.polynomial 55, [95, 82, 34, 18, 54], ⟨36, true, (17481/125000)⟩⟩, ⟨.polynomial 5, [86, 5, 84, 11, 46], ⟨358, true, (150937/1000000)⟩⟩, ⟨.polynomial 7, [85, 5, 7, 6, 47], ⟨389, true, (116787/500000)⟩⟩]
def state18 : List Endpoint := [⟨389, true, (116787/500000)⟩, ⟨358, true, (150937/1000000)⟩, ⟨36, true, (17481/125000)⟩, ⟨29, true, (59749/500000)⟩, ⟨569, true, (150469/500000)⟩, ⟨489, true, (70991/200000)⟩, ⟨139, true, (341491/1000000)⟩, ⟨138, true, (75299/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [13, 84, 40, 85, 56], ⟨356, true, (176401/1000000)⟩⟩, ⟨.polynomial 10, [92, 6, 40, 79, 61], ⟨148, true, (142519/500000)⟩⟩, ⟨.polynomial 11, [100, 78, 98, 15, 68], ⟨357, true, (19463/100000)⟩⟩, ⟨.polynomial 79, [40, 38, 13, 88, 60], ⟨16, true, (22893/125000)⟩⟩, ⟨.polynomial 56, [41, 80, 14, 20, 61], ⟨17, true, (193037/1000000)⟩⟩, ⟨.polynomial 57, [95, 9, 94, 32, 29], ⟨269, true, (168733/1000000)⟩⟩, ⟨.polynomial 80, [22, 83, 49, 85, 28], ⟨179, true, (99293/1000000)⟩⟩, ⟨.polynomial 14, [10, 85, 102, 21, 74], ⟨129, true, (120837/1000000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (120837/1000000)⟩, ⟨179, true, (99293/1000000)⟩, ⟨269, true, (168733/1000000)⟩, ⟨17, true, (193037/1000000)⟩, ⟨16, true, (22893/125000)⟩, ⟨357, true, (19463/100000)⟩, ⟨148, true, (142519/500000)⟩, ⟨356, true, (176401/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [22, 34, 2, 85, 61], ⟨279, true, (17937/100000)⟩⟩, ⟨.polynomial 59, [97, 4, 92, 29, 96, 105, 66], ⟨47, true, (109063/500000)⟩⟩, ⟨.polynomial 60, [23, 35, 20, 103, 47, 99, 79], ⟨126, true, (38329/200000)⟩⟩, ⟨.polynomial 61, [92, 104, 12, 101, 97, 100, 47], ⟨268, true, (122037/1000000)⟩⟩, ⟨.polynomial 81, [109, 28, 41, 49, 2, 97, 60], ⟨67, true, (72219/500000)⟩⟩, ⟨.polynomial 64, [110, 19, 40, 50, 55, 98, 61], ⟨69, true, (134827/500000)⟩⟩, ⟨.polynomial 65, [53, 98, 19, 107, 28, 42, 72], ⟨346, true, (32769/200000)⟩⟩, ⟨.polynomial 66, [56, 99, 104, 23, 105, 55, 77], ⟨456, true, (30561/200000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (30561/200000)⟩, ⟨346, true, (32769/200000)⟩, ⟨69, true, (134827/500000)⟩, ⟨67, true, (72219/500000)⟩, ⟨268, true, (122037/1000000)⟩, ⟨126, true, (38329/200000)⟩, ⟨47, true, (109063/500000)⟩, ⟨279, true, (17937/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 67, [29, 113, 26, 1, 53, 0, 85], ⟨146, true, (209951/1000000)⟩⟩, ⟨.polynomial 82, [55, 92, 61, 99, 22, 51, 70], ⟨578, true, (145493/1000000)⟩⟩, ⟨.polynomial 70, [106, 92, 101, 46, 31, 56, 66], ⟨568, true, (120711/500000)⟩⟩, ⟨.polynomial 71, [17, 103, 26, 46, 105, 52, 67], ⟨689, true, (100101/500000)⟩⟩, ⟨.polynomial 24, [118, 13, 30, 63, 57, 95, 77], ⟨79, true, (41801/250000)⟩⟩, ⟨.polynomial 25, [34, 94, 28, 96, 22, 14, 72], ⟨379, true, (27209/200000)⟩⟩, ⟨.polynomial 26, [24, 119, 7], ⟨34, true, (396693/1000000)⟩⟩, ⟨.polynomial 72, [13, 2, 100], ⟨49, true, (47833/100000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (47833/100000)⟩, ⟨34, true, (396693/1000000)⟩, ⟨379, true, (27209/200000)⟩, ⟨79, true, (41801/250000)⟩, ⟨689, true, (100101/500000)⟩, ⟨568, true, (120711/500000)⟩, ⟨578, true, (145493/1000000)⟩, ⟨146, true, (209951/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨49, true, (47833/100000)⟩, ⟨34, true, (396693/1000000)⟩, ⟨379, true, (27209/200000)⟩, ⟨79, true, (41801/250000)⟩, ⟨689, true, (100101/500000)⟩, ⟨568, true, (120711/500000)⟩, ⟨578, true, (145493/1000000)⟩, ⟨146, true, (209951/1000000)⟩, ⟨456, true, (30561/200000)⟩, ⟨346, true, (32769/200000)⟩, ⟨69, true, (134827/500000)⟩, ⟨67, true, (72219/500000)⟩, ⟨268, true, (122037/1000000)⟩, ⟨126, true, (38329/200000)⟩, ⟨279, true, (17937/100000)⟩, ⟨129, true, (120837/1000000)⟩, ⟨179, true, (99293/1000000)⟩, ⟨17, true, (193037/1000000)⟩, ⟨16, true, (22893/125000)⟩, ⟨357, true, (19463/100000)⟩, ⟨356, true, (176401/1000000)⟩, ⟨389, true, (116787/500000)⟩, ⟨36, true, (17481/125000)⟩, ⟨489, true, (70991/200000)⟩, ⟨139, true, (341491/1000000)⟩, ⟨138, true, (75299/250000)⟩, ⟨237, true, (10681/31250)⟩, ⟨48, true, (22819/62500)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (144059/200000)⟩, ⟨249, true, (718019/1000000)⟩, ⟨137, true, (365491/1000000)⟩, ⟨378, true, (32683/200000)⟩, ⟨78, true, (95239/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (17161/50000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨569, false, (92100940563/200000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 26, 29, 30, 31, 33, 35, 36, 37, 38, 40, 42, 43, 49, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [84, 17, 66], ⟨15, true, (379037/1000000)⟩⟩, ⟨.polynomial 83, [19, 83, 65], ⟨18, true, (46143/125000)⟩⟩, ⟨.polynomial 74, [84, 12, 6], ⟨89, true, (70357/125000)⟩⟩, ⟨.polynomial 75, [82, 81, 11], ⟨245, true, (67761/200000)⟩⟩, ⟨.polynomial 30, [23, 6, 69], ⟨359, true, (16947/40000)⟩⟩, ⟨.polynomial 84, [73, 72, 21], ⟨149, true, (285293/1000000)⟩⟩, ⟨.polynomial 77, [33, 68], ⟨248, true, (180459/1000000)⟩⟩, ⟨.polynomial 37, [30, 50], ⟨468, true, (182629/1000000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (182629/1000000)⟩, ⟨248, true, (180459/1000000)⟩, ⟨149, true, (285293/1000000)⟩, ⟨359, true, (16947/40000)⟩, ⟨245, true, (67761/200000)⟩, ⟨89, true, (70357/125000)⟩, ⟨18, true, (46143/125000)⟩, ⟨15, true, (379037/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [7], ⟨13, true, (379037/1000000)⟩⟩, ⟨.polynomial 41, [38], ⟨345, false, (55941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 19, 95, 32, 9, 39, 82], ⟨156, true, (356483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 20, 96, 33, 95, 30, 82], ⟨567, true, (105751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [72, 21, 97, 34, 95, 36, 6], ⟨169, true, (160459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 86, 23, 35, 46, 45, 76], ⟨678, true, (29953/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 80, 31, 98, 48, 92, 27], ⟨267, true, (111187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 81, 32, 99, 16, 92, 91], ⟨347, true, (114517/500000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (114517/500000)⟩, ⟨267, true, (111187/1000000)⟩, ⟨678, true, (29953/200000)⟩, ⟨169, true, (160459/1000000)⟩, ⟨567, true, (105751/1000000)⟩, ⟨156, true, (356483/1000000)⟩, ⟨345, false, (55941/200000)⟩, ⟨13, true, (379037/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 81, 19, 100, 44, 12, 46], ⟨247, true, (374117/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [72, 82, 20, 101, 102, 25, 52], ⟨467, true, (144699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [54, 4, 100, 29, 106, 44, 99], ⟨236, true, (15677/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 26, 32, 98, 100, 94, 44], ⟨368, true, (115429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 87, 34, 3, 70], ⟨279, false, (1276/3125)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 85, 33, 34, 51, 15, 44], ⟨469, true, (14037/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [71, 86, 34, 35, 36, 38, 85], ⟨679, true, (103777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 30, 97, 32, 111, 51, 110], ⟨26, true, (24097/200000)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (24097/200000)⟩, ⟨679, true, (103777/1000000)⟩, ⟨469, true, (14037/40000)⟩, ⟨279, false, (1276/3125)⟩, ⟨368, true, (115429/1000000)⟩, ⟨236, true, (15677/125000)⟩, ⟨467, true, (144699/1000000)⟩, ⟨247, true, (374117/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [71, 13, 98, 44, 14, 69], ⟨456, false, (35281/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [72, 91, 56, 44, 16, 24], ⟨17, true, (201819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [73, 92, 57, 45, 16, 64], ⟨347, false, (455823/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 14, 100, 101, 56, 22], ⟨356, true, (176693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 96, 99, 29, 114, 19], ⟨37, true, (428511/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 45, 96, 97, 56, 27, 26], ⟨78, true, (203433/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 46, 97, 98, 105, 55, 51], ⟨378, true, (8259/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [71, 8, 96, 19, 101, 23, 54], ⟨478, true, (21407/125000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (21407/125000)⟩, ⟨378, true, (8259/50000)⟩, ⟨78, true, (203433/500000)⟩, ⟨37, true, (428511/1000000)⟩, ⟨356, true, (176693/1000000)⟩, ⟨347, false, (455823/1000000)⟩, ⟨17, true, (201819/1000000)⟩, ⟨456, false, (35281/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (21407/125000)⟩, ⟨378, true, (8259/50000)⟩, ⟨78, true, (203433/500000)⟩, ⟨37, true, (428511/1000000)⟩, ⟨356, true, (176693/1000000)⟩, ⟨347, false, (455823/1000000)⟩, ⟨17, true, (201819/1000000)⟩, ⟨456, false, (35281/100000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (103777/1000000)⟩, ⟨469, true, (14037/40000)⟩, ⟨279, false, (1276/3125)⟩, ⟨368, true, (115429/1000000)⟩, ⟨236, true, (15677/125000)⟩, ⟨467, true, (144699/1000000)⟩, ⟨247, true, (374117/1000000)⟩, ⟨347, true, (114517/500000)⟩, ⟨267, true, (111187/1000000)⟩, ⟨678, true, (29953/200000)⟩, ⟨169, true, (160459/1000000)⟩, ⟨567, true, (105751/1000000)⟩, ⟨156, true, (356483/1000000)⟩, ⟨13, true, (379037/1000000)⟩, ⟨468, true, (182629/1000000)⟩, ⟨248, true, (180459/1000000)⟩, ⟨149, true, (285293/1000000)⟩, ⟨359, true, (16947/40000)⟩, ⟨245, true, (67761/200000)⟩, ⟨49, true, (47833/100000)⟩, ⟨379, true, (27209/200000)⟩, ⟨568, true, (120711/500000)⟩, ⟨578, true, (145493/1000000)⟩, ⟨456, true, (30561/200000)⟩, ⟨268, true, (122037/1000000)⟩, ⟨129, true, (120837/1000000)⟩, ⟨139, true, (341491/1000000)⟩, ⟨138, true, (75299/250000)⟩, ⟨135, true, (144059/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 32, 34, 37, 38, 40, 44, 47, 56, 57, 61, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [41, 64, 66, 31, 37, 36, 35], ⟨137, true, (184283/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [42, 65, 67, 32, 5, 13, 74], ⟨367, true, (26957/250000)⟩⟩, ⟨.polynomial 43, [19, 11], ⟨249, true, (360907/500000)⟩⟩, ⟨.polynomial 44, [1, 23], ⟨135, true, (720429/1000000)⟩⟩, ⟨.polynomial 45, [12, 89, 83], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 46, [90, 87, 28], ⟨48, true, (368629/1000000)⟩⟩, ⟨.polynomial 47, [90, 12, 73], ⟨15, true, (387819/1000000)⟩⟩, ⟨.polynomial 85, [20, 85, 11], ⟨235, true, (395109/1000000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (395109/1000000)⟩, ⟨15, true, (387819/1000000)⟩, ⟨48, true, (368629/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (720429/1000000)⟩, ⟨249, true, (360907/500000)⟩, ⟨367, true, (26957/250000)⟩, ⟨137, true, (184283/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [21, 25, 6], ⟨237, true, (344431/1000000)⟩⟩, ⟨.polynomial 86, [26, 42, 27], ⟨278, true, (382989/1000000)⟩⟩, ⟨.polynomial 1, [26, 39, 78], ⟨349, true, (458079/1000000)⟩⟩, ⟨.polynomial 51, [85, 23, 76], ⟨138, true, (301429/1000000)⟩⟩, ⟨.polynomial 52, [86, 85, 31], ⟨139, true, (346459/1000000)⟩⟩, ⟨.polynomial 53, [13, 81, 77], ⟨489, true, (44657/125000)⟩⟩, ⟨.polynomial 54, [34, 80, 23], ⟨569, true, (4727/15625)⟩⟩, ⟨.polynomial 4, [10, 49, 102, 12, 67], ⟨29, true, (60331/500000)⟩⟩]
def state27 : List Endpoint := [⟨29, true, (60331/500000)⟩, ⟨569, true, (4727/15625)⟩, ⟨489, true, (44657/125000)⟩, ⟨139, true, (346459/1000000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨349, true, (458079/1000000)⟩, ⟨278, true, (382989/1000000)⟩, ⟨237, true, (344431/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [104, 12, 38, 8, 76], ⟨123, true, (251727/1000000)⟩⟩, ⟨.polynomial 88, [39, 15, 20, 91, 56], ⟨36, true, (36881/250000)⟩⟩, ⟨.polynomial 5, [95, 6, 93, 14, 58], ⟨358, true, (150999/1000000)⟩⟩, ⟨.polynomial 7, [94, 6, 8, 7, 59], ⟨389, true, (118099/500000)⟩⟩, ⟨.polynomial 8, [16, 93, 46, 94, 67], ⟨356, true, (88357/500000)⟩⟩, ⟨.polynomial 10, [101, 7, 45, 46, 72], ⟨148, true, (28943/100000)⟩⟩, ⟨.polynomial 89, [108, 94, 15, 99, 70], ⟨45, true, (265117/1000000)⟩⟩, ⟨.polynomial 11, [109, 90, 107, 19, 80], ⟨357, true, (3893/20000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (3893/20000)⟩, ⟨45, true, (265117/1000000)⟩, ⟨148, true, (28943/100000)⟩, ⟨356, true, (88357/500000)⟩, ⟨389, true, (118099/500000)⟩, ⟨358, true, (150999/1000000)⟩, ⟨36, true, (36881/250000)⟩, ⟨123, true, (251727/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [46, 45, 17, 98, 72], ⟨16, true, (99401/500000)⟩⟩, ⟨.polynomial 56, [47, 92, 18, 24, 73], ⟨17, true, (206931/1000000)⟩⟩, ⟨.polynomial 57, [105, 11, 104, 36, 33], ⟨269, true, (21531/125000)⟩⟩, ⟨.polynomial 90, [42, 91, 17, 95, 38], ⟨478, true, (4311/25000)⟩⟩, ⟨.polynomial 80, [27, 96, 57, 97, 33], ⟨179, true, (51477/500000)⟩⟩, ⟨.polynomial 14, [13, 54, 112, 26, 87], ⟨129, true, (122571/1000000)⟩⟩, ⟨.polynomial 58, [27, 39, 3, 98, 74], ⟨279, true, (183079/1000000)⟩⟩, ⟨.polynomial 59, [108, 5, 103, 34, 107, 115, 79], ⟨47, true, (14167/62500)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (14167/62500)⟩, ⟨279, true, (183079/1000000)⟩, ⟨129, true, (122571/1000000)⟩, ⟨179, true, (51477/500000)⟩, ⟨478, true, (4311/25000)⟩, ⟨269, true, (21531/125000)⟩, ⟨17, true, (206931/1000000)⟩, ⟨16, true, (99401/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [28, 40, 25, 45, 54, 110, 92], ⟨126, true, (12389/62500)⟩⟩, ⟨.polynomial 91, [28, 107, 112, 55, 118, 16, 73], ⟨26, true, (120893/1000000)⟩⟩, ⟨.polynomial 62, [11, 108, 66, 56, 119, 30, 74], ⟨56, true, (103727/500000)⟩⟩, ⟨.polynomial 81, [120, 34, 49, 57, 3, 109, 75], ⟨67, true, (9553/62500)⟩⟩, ⟨.polynomial 64, [121, 23, 46, 58, 64, 110, 76], ⟨69, true, (36359/125000)⟩⟩, ⟨.polynomial 92, [116, 25, 60, 20, 61, 111, 77], ⟨268, true, (125919/1000000)⟩⟩, ⟨.polynomial 65, [62, 111, 24, 51, 35, 50, 87], ⟨346, true, (41381/250000)⟩⟩, ⟨.polynomial 66, [66, 112, 117, 28, 118, 65, 92], ⟨456, true, (154117/1000000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (154117/1000000)⟩, ⟨346, true, (41381/250000)⟩, ⟨268, true, (125919/1000000)⟩, ⟨69, true, (36359/125000)⟩, ⟨67, true, (9553/62500)⟩, ⟨56, true, (103727/500000)⟩, ⟨26, true, (120893/1000000)⟩, ⟨126, true, (12389/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨456, true, (154117/1000000)⟩, ⟨346, true, (41381/250000)⟩, ⟨268, true, (125919/1000000)⟩, ⟨69, true, (36359/125000)⟩, ⟨67, true, (9553/62500)⟩, ⟨56, true, (103727/500000)⟩, ⟨26, true, (120893/1000000)⟩, ⟨126, true, (12389/62500)⟩, ⟨47, true, (14167/62500)⟩, ⟨279, true, (183079/1000000)⟩, ⟨129, true, (122571/1000000)⟩, ⟨179, true, (51477/500000)⟩, ⟨478, true, (4311/25000)⟩, ⟨17, true, (206931/1000000)⟩, ⟨16, true, (99401/500000)⟩, ⟨357, true, (3893/20000)⟩, ⟨148, true, (28943/100000)⟩, ⟨356, true, (88357/500000)⟩, ⟨389, true, (118099/500000)⟩, ⟨358, true, (150999/1000000)⟩, ⟨36, true, (36881/250000)⟩, ⟨489, true, (44657/125000)⟩, ⟨139, true, (346459/1000000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨237, true, (344431/1000000)⟩, ⟨15, true, (387819/1000000)⟩, ⟨48, true, (368629/1000000)⟩, ⟨135, true, (720429/1000000)⟩, ⟨249, true, (360907/500000)⟩, ⟨137, true, (184283/500000)⟩, ⟨378, true, (8259/50000)⟩, ⟨78, true, (203433/500000)⟩, ⟨469, true, (14037/40000)⟩, ⟨368, true, (115429/1000000)⟩, ⟨678, true, (29953/200000)⟩, ⟨169, true, (160459/1000000)⟩, ⟨567, true, (105751/1000000)⟩, ⟨13, true, (379037/1000000)⟩, ⟨468, true, (182629/1000000)⟩, ⟨379, true, (27209/200000)⟩, ⟨568, true, (120711/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 26, 27, 28, 31, 33, 34, 36, 37, 39, 41, 42, 50, 52, 58, 59, 60, 62, 63, 69, 70, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 93, [37, 32, 22, 88, 86, 1, 62], ⟨146, true, (224033/1000000)⟩⟩, ⟨.polynomial 94, [37, 22, 35, 74, 41, 72, 48], ⟨578, true, (149321/1000000)⟩⟩, ⟨.polynomial 70, [82, 70, 77, 35, 29, 40, 45], ⟨568, true, (61267/250000)⟩⟩, ⟨.polynomial 71, [19, 79, 26, 35, 81, 38, 46], ⟨689, true, (204741/1000000)⟩⟩, ⟨.polynomial 24, [93, 15, 29, 43, 41, 73, 55], ⟨79, true, (88477/500000)⟩⟩, ⟨.polynomial 25, [32, 72, 28, 74, 24, 16, 50], ⟨379, true, (136779/1000000)⟩⟩, ⟨.polynomial 95, [12, 94, 88], ⟨24, true, (306893/1000000)⟩⟩, ⟨.polynomial 26, [27, 95, 8], ⟨34, true, (12689/31250)⟩⟩]
def state31 : List Endpoint := [⟨34, true, (12689/31250)⟩, ⟨24, true, (306893/1000000)⟩, ⟨379, true, (136779/1000000)⟩, ⟨79, true, (88477/500000)⟩, ⟨689, true, (204741/1000000)⟩, ⟨568, true, (61267/250000)⟩, ⟨578, true, (149321/1000000)⟩, ⟨146, true, (224033/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 72, [16, 3, 79], ⟨49, true, (248313/500000)⟩⟩, ⟨.polynomial 28, [96, 22, 79], ⟨15, true, (392931/1000000)⟩⟩, ⟨.polynomial 96, [97, 5, 79], ⟨59, true, (181477/500000)⟩⟩, ⟨.polynomial 83, [25, 96, 79], ⟨18, true, (192401/500000)⟩⟩, ⟨.polynomial 74, [97, 15, 8], ⟨89, true, (588613/1000000)⟩⟩, ⟨.polynomial 75, [95, 94, 13], ⟨245, true, (340117/1000000)⟩⟩, ⟨.polynomial 30, [29, 8, 83], ⟨359, true, (424429/1000000)⟩⟩, ⟨.polynomial 84, [87, 86, 26], ⟨149, true, (144477/500000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (144477/500000)⟩, ⟨359, true, (424429/1000000)⟩, ⟨245, true, (340117/1000000)⟩, ⟨89, true, (588613/1000000)⟩, ⟨18, true, (192401/500000)⟩, ⟨59, true, (181477/500000)⟩, ⟨15, true, (392931/1000000)⟩, ⟨49, true, (248313/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [28, 87, 83], ⟨489, true, (8961/25000)⟩⟩, ⟨.polynomial 77, [43, 83], ⟨248, true, (182201/1000000)⟩⟩, ⟨.polynomial 37, [1, 65], ⟨468, true, (92211/500000)⟩⟩, ⟨.polynomial 39, [9], ⟨13, true, (392931/1000000)⟩⟩, ⟨.polynomial 41, [47], ⟨345, false, (279571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [85, 22, 109, 41, 11, 48, 96], ⟨156, true, (359829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 23, 110, 42, 109, 37, 96], ⟨567, true, (52877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [87, 24, 111, 43, 109, 45, 7], ⟨169, true, (163803/1000000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (163803/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨156, true, (359829/1000000)⟩, ⟨345, false, (279571/1000000)⟩, ⟨13, true, (392931/1000000)⟩, ⟨468, true, (92211/500000)⟩, ⟨248, true, (182201/1000000)⟩, ⟨489, true, (8961/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 100, 27, 44, 55, 54, 91], ⟨678, true, (38811/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 95, 38, 112, 31, 106, 32], ⟨267, true, (1754/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 96, 39, 113, 18, 106, 105], ⟨347, true, (57597/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [86, 96, 22, 114, 20, 13, 55], ⟨247, true, (37599/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [87, 97, 23, 115, 116, 28, 60], ⟨467, true, (147079/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [70, 4, 114, 33, 120, 53, 113], ⟨236, true, (393/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 29, 37, 112, 114, 108, 53], ⟨368, true, (57727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [85, 102, 40, 3, 85], ⟨279, false, (406447/1000000)⟩⟩]
def state34 : List Endpoint := [⟨279, false, (406447/1000000)⟩, ⟨368, true, (57727/500000)⟩, ⟨236, true, (393/3125)⟩, ⟨467, true, (147079/1000000)⟩, ⟨247, true, (37599/100000)⟩, ⟨347, true, (57597/250000)⟩, ⟨267, true, (1754/15625)⟩, ⟨678, true, (38811/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [86, 103, 41, 4, 14, 15], ⟨478, true, (173301/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [86, 101, 35, 40, 61, 17, 16], ⟨469, true, (4439/12500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [87, 102, 36, 41, 43, 45, 101], ⟨679, true, (52397/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [86, 13, 112, 52, 14, 84], ⟨456, false, (175957/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [87, 106, 65, 51, 16, 26], ⟨17, true, (10531/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [88, 107, 66, 52, 16, 80], ⟨347, false, (45419/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [88, 14, 114, 115, 65, 23], ⟨356, true, (176831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [88, 109, 111, 113, 31, 128, 19], ⟨37, true, (109737/250000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (109737/250000)⟩, ⟨356, true, (176831/1000000)⟩, ⟨347, false, (45419/100000)⟩, ⟨17, true, (10531/50000)⟩, ⟨456, false, (175957/500000)⟩, ⟨679, true, (52397/500000)⟩, ⟨469, true, (4439/12500)⟩, ⟨478, true, (173301/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (109737/250000)⟩, ⟨356, true, (176831/1000000)⟩, ⟨347, false, (45419/100000)⟩, ⟨17, true, (10531/50000)⟩, ⟨456, false, (175957/500000)⟩, ⟨679, true, (52397/500000)⟩, ⟨469, true, (4439/12500)⟩, ⟨478, true, (173301/1000000)⟩, ⟨279, false, (406447/1000000)⟩, ⟨368, true, (57727/500000)⟩, ⟨236, true, (393/3125)⟩, ⟨467, true, (147079/1000000)⟩, ⟨247, true, (37599/100000)⟩, ⟨347, true, (57597/250000)⟩, ⟨267, true, (1754/15625)⟩, ⟨678, true, (38811/250000)⟩, ⟨169, true, (163803/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨156, true, (359829/1000000)⟩, ⟨13, true, (392931/1000000)⟩, ⟨468, true, (92211/500000)⟩, ⟨248, true, (182201/1000000)⟩, ⟨149, true, (144477/500000)⟩, ⟨359, true, (424429/1000000)⟩, ⟨245, true, (340117/1000000)⟩, ⟨89, true, (588613/1000000)⟩, ⟨18, true, (192401/500000)⟩, ⟨59, true, (181477/500000)⟩, ⟨49, true, (248313/500000)⟩, ⟨24, true, (306893/1000000)⟩, ⟨379, true, (136779/1000000)⟩, ⟨568, true, (61267/250000)⟩, ⟨578, true, (149321/1000000)⟩, ⟨456, true, (154117/1000000)⟩, ⟨268, true, (125919/1000000)⟩, ⟨56, true, (103727/500000)⟩, ⟨26, true, (120893/1000000)⟩, ⟨129, true, (122571/1000000)⟩, ⟨179, true, (51477/500000)⟩, ⟨389, true, (118099/500000)⟩, ⟨139, true, (346459/1000000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨48, true, (368629/1000000)⟩, ⟨135, true, (720429/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 37, 38, 40, 42, 45, 46, 50, 51, 58, 62, 63, 66, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [51, 38, 74, 75, 42, 26, 25], ⟨78, true, (417503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [52, 39, 75, 76, 82, 42, 40], ⟨378, true, (165771/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 72, 74, 34, 45, 43, 42], ⟨137, true, (370079/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 73, 75, 35, 4, 12, 82], ⟨367, true, (107851/1000000)⟩⟩, ⟨.polynomial 43, [18, 9], ⟨249, true, (7239/10000)⟩⟩, ⟨.polynomial 44, [1, 22], ⟨135, true, (144091/200000)⟩⟩, ⟨.polynomial 46, [97, 94, 26], ⟨48, true, (185211/500000)⟩⟩, ⟨.polynomial 47, [97, 10, 80], ⟨15, true, (19831/50000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (19831/50000)⟩, ⟨48, true, (185211/500000)⟩, ⟨135, true, (144091/200000)⟩, ⟨249, true, (7239/10000)⟩, ⟨367, true, (107851/1000000)⟩, ⟨137, true, (370079/1000000)⟩, ⟨378, true, (165771/1000000)⟩, ⟨78, true, (417503/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 85, [18, 92, 9], ⟨235, true, (395591/1000000)⟩⟩, ⟨.polynomial 78, [19, 23, 5], ⟨237, true, (345867/1000000)⟩⟩, ⟨.polynomial 86, [24, 44, 25], ⟨278, true, (393419/1000000)⟩⟩, ⟨.polynomial 1, [24, 41, 85], ⟨349, true, (460167/1000000)⟩⟩, ⟨.polynomial 51, [92, 21, 83], ⟨138, true, (150727/500000)⟩⟩, ⟨.polynomial 52, [93, 92, 29], ⟨139, true, (349803/1000000)⟩⟩, ⟨.polynomial 53, [21, 88, 84], ⟨489, true, (359301/1000000)⟩⟩, ⟨.polynomial 54, [32, 87, 20], ⟨569, true, (75887/250000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (75887/250000)⟩, ⟨489, true, (359301/1000000)⟩, ⟨139, true, (349803/1000000)⟩, ⟨138, true, (150727/500000)⟩, ⟨349, true, (460167/1000000)⟩, ⟨278, true, (393419/1000000)⟩, ⟨237, true, (345867/1000000)⟩, ⟨235, true, (395591/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 4, [45, 53, 109, 11, 74], ⟨29, true, (3039/25000)⟩⟩, ⟨.polynomial 87, [111, 11, 36, 8, 83], ⟨123, true, (10333/40000)⟩⟩, ⟨.polynomial 88, [37, 14, 18, 98, 63], ⟨36, true, (38013/250000)⟩⟩, ⟨.polynomial 5, [102, 6, 100, 13, 65], ⟨358, true, (151007/1000000)⟩⟩, ⟨.polynomial 7, [101, 6, 8, 7, 66], ⟨389, true, (118759/500000)⟩⟩, ⟨.polynomial 8, [15, 100, 44, 101, 74], ⟨356, true, (35367/200000)⟩⟩, ⟨.polynomial 10, [108, 7, 43, 44, 79], ⟨148, true, (3651/12500)⟩⟩, ⟨.polynomial 89, [115, 101, 15, 106, 77], ⟨45, true, (266537/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (266537/1000000)⟩, ⟨148, true, (3651/12500)⟩, ⟨356, true, (35367/200000)⟩, ⟨389, true, (118759/500000)⟩, ⟨358, true, (151007/1000000)⟩, ⟨36, true, (38013/250000)⟩, ⟨123, true, (10333/40000)⟩, ⟨29, true, (3039/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 11, [116, 97, 114, 18, 87], ⟨357, true, (194653/1000000)⟩⟩, ⟨.polynomial 79, [44, 43, 17, 105, 79], ⟨16, true, (207031/1000000)⟩⟩, ⟨.polynomial 56, [45, 99, 18, 23, 80], ⟨17, true, (6653/31250)⟩⟩, ⟨.polynomial 57, [112, 11, 111, 33, 31], ⟨269, true, (34813/200000)⟩⟩, ⟨.polynomial 90, [40, 98, 17, 102, 36], ⟨478, true, (3521/20000)⟩⟩, ⟨.polynomial 80, [26, 103, 59, 104, 31], ⟨179, true, (12973/125000)⟩⟩, ⟨.polynomial 14, [13, 52, 119, 25, 94], ⟨129, true, (30913/250000)⟩⟩, ⟨.polynomial 58, [26, 36, 3, 105, 81], ⟨279, true, (92669/500000)⟩⟩]
def state39 : List Endpoint := [⟨279, true, (92669/500000)⟩, ⟨129, true, (30913/250000)⟩, ⟨179, true, (12973/125000)⟩, ⟨478, true, (3521/20000)⟩, ⟨269, true, (34813/200000)⟩, ⟨17, true, (6653/31250)⟩, ⟨16, true, (207031/1000000)⟩, ⟨357, true, (194653/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 97, [112, 59, 111, 24, 18, 67, 98], ⟨169, true, (16631/100000)⟩⟩, ⟨.polynomial 59, [116, 6, 111, 33, 115, 123, 87], ⟨47, true, (28877/125000)⟩⟩, ⟨.polynomial 60, [28, 70, 26, 44, 53, 118, 100], ⟨126, true, (20151/100000)⟩⟩, ⟨.polynomial 91, [64, 115, 120, 54, 126, 17, 81], ⟨26, true, (123589/1000000)⟩⟩, ⟨.polynomial 62, [12, 116, 69, 55, 127, 30, 82], ⟨56, true, (2113/10000)⟩⟩, ⟨.polynomial 81, [128, 34, 48, 56, 3, 117, 83], ⟨67, true, (19711/125000)⟩⟩, ⟨.polynomial 64, [129, 24, 44, 57, 66, 118, 84], ⟨69, true, (37839/125000)⟩⟩, ⟨.polynomial 92, [124, 26, 59, 21, 60, 119, 85], ⟨268, true, (128461/1000000)⟩⟩]
def state40 : List Endpoint := [⟨268, true, (128461/1000000)⟩, ⟨69, true, (37839/125000)⟩, ⟨67, true, (19711/125000)⟩, ⟨56, true, (2113/10000)⟩, ⟨26, true, (123589/1000000)⟩, ⟨126, true, (20151/100000)⟩, ⟨47, true, (28877/125000)⟩, ⟨169, true, (16631/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨268, true, (128461/1000000)⟩, ⟨69, true, (37839/125000)⟩, ⟨67, true, (19711/125000)⟩, ⟨56, true, (2113/10000)⟩, ⟨26, true, (123589/1000000)⟩, ⟨126, true, (20151/100000)⟩, ⟨47, true, (28877/125000)⟩, ⟨169, true, (16631/100000)⟩, ⟨279, true, (92669/500000)⟩, ⟨129, true, (30913/250000)⟩, ⟨179, true, (12973/125000)⟩, ⟨478, true, (3521/20000)⟩, ⟨269, true, (34813/200000)⟩, ⟨17, true, (6653/31250)⟩, ⟨16, true, (207031/1000000)⟩, ⟨357, true, (194653/1000000)⟩, ⟨148, true, (3651/12500)⟩, ⟨356, true, (35367/200000)⟩, ⟨389, true, (118759/500000)⟩, ⟨358, true, (151007/1000000)⟩, ⟨36, true, (38013/250000)⟩, ⟨29, true, (3039/25000)⟩, ⟨489, true, (359301/1000000)⟩, ⟨139, true, (349803/1000000)⟩, ⟨138, true, (150727/500000)⟩, ⟨349, true, (460167/1000000)⟩, ⟨237, true, (345867/1000000)⟩, ⟨15, true, (19831/50000)⟩, ⟨48, true, (185211/500000)⟩, ⟨135, true, (144091/200000)⟩, ⟨249, true, (7239/10000)⟩, ⟨137, true, (370079/1000000)⟩, ⟨378, true, (165771/1000000)⟩, ⟨78, true, (417503/1000000)⟩, ⟨469, true, (4439/12500)⟩, ⟨368, true, (57727/500000)⟩, ⟨678, true, (38811/250000)⟩, ⟨567, true, (52877/500000)⟩, ⟨13, true, (392931/1000000)⟩, ⟨468, true, (92211/500000)⟩, ⟨359, true, (424429/1000000)⟩, ⟨245, true, (340117/1000000)⟩, ⟨49, true, (248313/500000)⟩, ⟨24, true, (306893/1000000)⟩, ⟨379, true, (136779/1000000)⟩, ⟨568, true, (61267/250000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, 37, 38, 39, 46, 49, 55, 57, 59, 60, 63, 64, 68, 69, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 98, [28, 81, 22, 20, 42, 35, 62], ⟨346, true, (167577/1000000)⟩⟩, ⟨.polynomial 66, [42, 82, 87, 26, 88, 41, 62], ⟨456, true, (154641/1000000)⟩⟩, ⟨.polynomial 93, [40, 36, 25, 95, 93, 1, 69], ⟨146, true, (232747/1000000)⟩⟩, ⟨.polynomial 94, [40, 25, 39, 81, 48, 79, 55], ⟨578, true, (151467/1000000)⟩⟩, ⟨.polynomial 99, [47, 78, 34, 96, 25, 83, 70], ⟨257, true, (2587/20000)⟩⟩, ⟨.polynomial 70, [90, 78, 85, 40, 34, 44, 53], ⟨568, true, (61719/250000)⟩⟩, ⟨.polynomial 71, [22, 87, 30, 40, 89, 13, 54], ⟨689, true, (51901/250000)⟩⟩, ⟨.polynomial 24, [101, 17, 34, 51, 45, 81, 63], ⟨79, true, (90393/500000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (90393/500000)⟩, ⟨689, true, (51901/250000)⟩, ⟨568, true, (61719/250000)⟩, ⟨257, true, (2587/20000)⟩, ⟨578, true, (151467/1000000)⟩, ⟨146, true, (232747/1000000)⟩, ⟨456, true, (154641/1000000)⟩, ⟨346, true, (167577/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [37, 80, 32, 82, 27, 18, 58], ⟨379, true, (136941/1000000)⟩⟩, ⟨.polynomial 100, [105, 79, 47], ⟨123, true, (6711/25000)⟩⟩, ⟨.polynomial 95, [14, 103, 97], ⟨24, true, (309589/1000000)⟩⟩, ⟨.polynomial 26, [31, 104, 10], ⟨34, true, (412629/1000000)⟩⟩, ⟨.polynomial 72, [18, 4, 88], ⟨49, true, (252401/500000)⟩⟩, ⟨.polynomial 28, [105, 26, 88], ⟨15, true, (24931/62500)⟩⟩, ⟨.polynomial 96, [106, 6, 88], ⟨59, true, (183393/500000)⟩⟩, ⟨.polynomial 83, [29, 105, 88], ⟨18, true, (393031/1000000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (393031/1000000)⟩, ⟨59, true, (183393/500000)⟩, ⟨15, true, (24931/62500)⟩, ⟨49, true, (252401/500000)⟩, ⟨34, true, (412629/1000000)⟩, ⟨24, true, (309589/1000000)⟩, ⟨123, true, (6711/25000)⟩, ⟨379, true, (136941/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [106, 17, 9], ⟨89, true, (150829/250000)⟩⟩, ⟨.polynomial 75, [104, 103, 15], ⟨245, true, (340641/1000000)⟩⟩, ⟨.polynomial 30, [33, 9, 92], ⟨359, true, (212297/500000)⟩⟩, ⟨.polynomial 31, [101, 100, 26], ⟨139, true, (35231/100000)⟩⟩, ⟨.polynomial 84, [97, 96, 30], ⟨149, true, (36223/125000)⟩⟩, ⟨.polynomial 33, [32, 97, 93], ⟨489, true, (7241/20000)⟩⟩, ⟨.polynomial 34, [18, 96, 94], ⟨589, true, (337467/1000000)⟩⟩, ⟨.polynomial 77, [51, 94], ⟨248, true, (183087/1000000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (183087/1000000)⟩, ⟨589, true, (337467/1000000)⟩, ⟨489, true, (7241/20000)⟩, ⟨149, true, (36223/125000)⟩, ⟨139, true, (35231/100000)⟩, ⟨359, true, (212297/500000)⟩, ⟨245, true, (340641/1000000)⟩, ⟨89, true, (150829/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [2, 76], ⟨468, true, (4657/25000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (24931/62500)⟩⟩, ⟨.polynomial 41, [55], ⟨345, false, (55909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [96, 26, 120, 47, 13, 56, 107], ⟨156, true, (361497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [95, 109, 29, 48, 61, 60, 100], ⟨678, true, (157753/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [94, 104, 42, 121, 33, 115, 34], ⟨267, true, (113121/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 105, 43, 122, 18, 115, 114], ⟨347, true, (11567/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [95, 105, 23, 123, 20, 13, 61], ⟨247, true, (189093/500000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (189093/500000)⟩, ⟨347, true, (11567/50000)⟩, ⟨267, true, (113121/1000000)⟩, ⟨678, true, (157753/1000000)⟩, ⟨156, true, (361497/1000000)⟩, ⟨345, false, (55909/200000)⟩, ⟨13, true, (24931/62500)⟩, ⟨468, true, (4657/25000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [96, 106, 24, 124, 125, 30, 66], ⟨467, true, (37049/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [96, 106, 123, 47, 25, 43, 105], ⟨679, true, (52639/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [80, 5, 124, 36, 130, 60, 123], ⟨236, true, (125947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [95, 32, 40, 122, 124, 118, 59], ⟨368, true, (1804/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [95, 112, 44, 4, 95], ⟨279, false, (404251/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [95, 110, 37, 42, 67, 16, 15], ⟨469, true, (178529/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [94, 10, 120, 55, 12, 24], ⟨16, true, (105271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [95, 11, 121, 56, 12, 93], ⟨456, false, (87871/250000)⟩⟩]
def state45 : List Endpoint := [⟨456, false, (87871/250000)⟩, ⟨16, true, (105271/500000)⟩, ⟨469, true, (178529/500000)⟩, ⟨279, false, (404251/1000000)⟩, ⟨368, true, (1804/15625)⟩, ⟨236, true, (125947/1000000)⟩, ⟨679, true, (52639/500000)⟩, ⟨467, true, (37049/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨456, false, (87871/250000)⟩, ⟨16, true, (105271/500000)⟩, ⟨469, true, (178529/500000)⟩, ⟨279, false, (404251/1000000)⟩, ⟨368, true, (1804/15625)⟩, ⟨236, true, (125947/1000000)⟩, ⟨679, true, (52639/500000)⟩, ⟨467, true, (37049/250000)⟩, ⟨247, true, (189093/500000)⟩, ⟨347, true, (11567/50000)⟩, ⟨267, true, (113121/1000000)⟩, ⟨678, true, (157753/1000000)⟩, ⟨156, true, (361497/1000000)⟩, ⟨345, false, (55909/200000)⟩, ⟨13, true, (24931/62500)⟩, ⟨468, true, (4657/25000)⟩, ⟨248, true, (183087/1000000)⟩, ⟨589, true, (337467/1000000)⟩, ⟨489, true, (7241/20000)⟩, ⟨149, true, (36223/125000)⟩, ⟨139, true, (35231/100000)⟩, ⟨359, true, (212297/500000)⟩, ⟨245, true, (340641/1000000)⟩, ⟨89, true, (150829/250000)⟩, ⟨18, true, (393031/1000000)⟩, ⟨59, true, (183393/500000)⟩, ⟨15, true, (24931/62500)⟩, ⟨49, true, (252401/500000)⟩, ⟨34, true, (412629/1000000)⟩, ⟨24, true, (309589/1000000)⟩, ⟨123, true, (6711/25000)⟩, ⟨379, true, (136941/1000000)⟩, ⟨568, true, (61719/250000)⟩, ⟨257, true, (2587/20000)⟩, ⟨578, true, (151467/1000000)⟩, ⟨456, true, (154641/1000000)⟩, ⟨268, true, (128461/1000000)⟩, ⟨69, true, (37839/125000)⟩, ⟨56, true, (2113/10000)⟩, ⟨26, true, (123589/1000000)⟩, ⟨169, true, (16631/100000)⟩, ⟨129, true, (30913/250000)⟩, ⟨179, true, (12973/125000)⟩, ⟨269, true, (34813/200000)⟩, ⟨357, true, (194653/1000000)⟩, ⟨389, true, (118759/500000)⟩, ⟨138, true, (150727/500000)⟩, ⟨48, true, (185211/500000)⟩, ⟨135, true, (144091/200000)⟩, ⟨249, true, (7239/10000)⟩, ⟨137, true, (370079/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 40, 41, 43, 44, 47, 49, 50, 52, 55, 58, 64, 68, 69, 70, 71, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [62, 80, 50, 44, 14, 26], ⟨17, true, (107259/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [63, 81, 51, 45, 14, 55], ⟨347, false, (453403/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 42, 88, 89, 50, 23], ⟨356, true, (8843/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 83, 85, 87, 31, 102, 17], ⟨37, true, (44391/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 46, 85, 86, 102, 5, 41], ⟨67, true, (160727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 47, 86, 87, 52, 29, 28], ⟨78, true, (4233/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [65, 48, 87, 88, 94, 52, 51], ⟨378, true, (3321/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [65, 13, 88, 14, 56, 50], ⟨279, true, (186043/1000000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (186043/1000000)⟩, ⟨378, true, (3321/20000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (160727/1000000)⟩, ⟨37, true, (44391/100000)⟩, ⟨356, true, (8843/50000)⟩, ⟨347, false, (453403/1000000)⟩, ⟨17, true, (107259/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 85, 87, 42, 56, 54, 28], ⟨137, true, (14863/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 86, 88, 43, 6, 13, 95], ⟨367, true, (21571/200000)⟩⟩, ⟨.polynomial 43, [20, 16], ⟨249, true, (725249/1000000)⟩⟩, ⟨.polynomial 44, [1, 62], ⟨135, true, (720459/1000000)⟩⟩, ⟨.polynomial 46, [110, 107, 27], ⟨48, true, (9307/25000)⟩⟩, ⟨.polynomial 47, [110, 12, 93], ⟨15, true, (200259/500000)⟩⟩, ⟨.polynomial 78, [19, 24, 4], ⟨237, true, (346923/1000000)⟩⟩, ⟨.polynomial 101, [48, 7, 94], ⟨259, true, (408393/1000000)⟩⟩]
def state47 : List Endpoint := [⟨259, true, (408393/1000000)⟩, ⟨237, true, (346923/1000000)⟩, ⟨15, true, (200259/500000)⟩, ⟨48, true, (9307/25000)⟩, ⟨135, true, (720459/1000000)⟩, ⟨249, true, (725249/1000000)⟩, ⟨367, true, (21571/200000)⟩, ⟨137, true, (14863/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 86, [26, 52, 27], ⟨278, true, (79867/200000)⟩⟩, ⟨.polynomial 1, [26, 48, 98], ⟨349, true, (461281/1000000)⟩⟩, ⟨.polynomial 51, [105, 22, 96], ⟨138, true, (18841/62500)⟩⟩, ⟨.polynomial 54, [70, 98, 25], ⟨569, true, (9501/31250)⟩⟩, ⟨.polynomial 4, [49, 61, 120, 9, 86], ⟨29, true, (30619/250000)⟩⟩, ⟨.polynomial 88, [35, 11, 17, 108, 74], ⟨36, true, (77037/500000)⟩⟩, ⟨.polynomial 5, [112, 3, 110, 10, 76], ⟨358, true, (4719/31250)⟩⟩, ⟨.polynomial 7, [111, 43, 5, 4, 77], ⟨389, true, (59577/250000)⟩⟩]
def state48 : List Endpoint := [⟨389, true, (59577/250000)⟩, ⟨358, true, (4719/31250)⟩, ⟨36, true, (77037/500000)⟩, ⟨29, true, (30619/250000)⟩, ⟨569, true, (9501/31250)⟩, ⟨138, true, (18841/62500)⟩, ⟨349, true, (461281/1000000)⟩, ⟨278, true, (79867/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 8, [12, 110, 45, 111, 85], ⟨356, true, (176861/1000000)⟩⟩, ⟨.polynomial 10, [118, 43, 41, 44, 90], ⟨148, true, (294321/1000000)⟩⟩, ⟨.polynomial 89, [125, 111, 12, 116, 88], ⟨45, true, (53433/200000)⟩⟩, ⟨.polynomial 11, [126, 107, 124, 15, 97], ⟨357, true, (97327/500000)⟩⟩, ⟨.polynomial 79, [42, 40, 14, 115, 90], ⟨16, true, (105359/500000)⟩⟩, ⟨.polynomial 56, [43, 109, 15, 20, 91], ⟨17, true, (215911/1000000)⟩⟩, ⟨.polynomial 57, [122, 10, 121, 32, 30], ⟨269, true, (174919/1000000)⟩⟩, ⟨.polynomial 90, [39, 108, 14, 112, 34], ⟨478, true, (22359/125000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (22359/125000)⟩, ⟨269, true, (174919/1000000)⟩, ⟨17, true, (215911/1000000)⟩, ⟨16, true, (105359/500000)⟩, ⟨357, true, (97327/500000)⟩, ⟨45, true, (53433/200000)⟩, ⟨148, true, (294321/1000000)⟩, ⟨356, true, (176861/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨478, true, (22359/125000)⟩, ⟨269, true, (174919/1000000)⟩, ⟨17, true, (215911/1000000)⟩, ⟨16, true, (105359/500000)⟩, ⟨357, true, (97327/500000)⟩, ⟨45, true, (53433/200000)⟩, ⟨148, true, (294321/1000000)⟩, ⟨356, true, (176861/1000000)⟩, ⟨389, true, (59577/250000)⟩, ⟨358, true, (4719/31250)⟩, ⟨36, true, (77037/500000)⟩, ⟨29, true, (30619/250000)⟩, ⟨569, true, (9501/31250)⟩, ⟨138, true, (18841/62500)⟩, ⟨259, true, (408393/1000000)⟩, ⟨237, true, (346923/1000000)⟩, ⟨15, true, (200259/500000)⟩, ⟨48, true, (9307/25000)⟩, ⟨135, true, (720459/1000000)⟩, ⟨249, true, (725249/1000000)⟩, ⟨137, true, (14863/40000)⟩, ⟨378, true, (3321/20000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (160727/1000000)⟩, ⟨37, true, (44391/100000)⟩, ⟨347, false, (453403/1000000)⟩, ⟨469, true, (178529/500000)⟩, ⟨368, true, (1804/15625)⟩, ⟨236, true, (125947/1000000)⟩, ⟨679, true, (52639/500000)⟩, ⟨678, true, (157753/1000000)⟩, ⟨13, true, (24931/62500)⟩, ⟨468, true, (4657/25000)⟩, ⟨248, true, (183087/1000000)⟩, ⟨589, true, (337467/1000000)⟩, ⟨489, true, (7241/20000)⟩, ⟨149, true, (36223/125000)⟩, ⟨139, true, (35231/100000)⟩, ⟨245, true, (340641/1000000)⟩, ⟨59, true, (183393/500000)⟩, ⟨49, true, (252401/500000)⟩, ⟨24, true, (309589/1000000)⟩, ⟨123, true, (6711/25000)⟩, ⟨379, true, (136941/1000000)⟩, ⟨568, true, (61719/250000)⟩, ⟨456, true, (154641/1000000)⟩, ⟨56, true, (2113/10000)⟩, ⟨26, true, (123589/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 34, 36, 37, 38, 43, 46, 47, 48, 49, 50, 51, 52, 54, 57, 59, 61, 62, 63, 64, 67, 70, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [20, 78, 43, 79, 25], ⟨179, true, (6519/62500)⟩⟩, ⟨.polynomial 14, [12, 37, 94, 20, 69], ⟨129, true, (24849/200000)⟩⟩, ⟨.polynomial 58, [21, 31, 3, 80, 57], ⟨279, true, (186489/1000000)⟩⟩, ⟨.polynomial 97, [87, 42, 86, 19, 40, 49, 73], ⟨169, true, (84661/500000)⟩⟩, ⟨.polynomial 59, [91, 6, 86, 28, 90, 98, 63], ⟨47, true, (23311/100000)⟩⟩, ⟨.polynomial 60, [23, 52, 21, 33, 36, 93, 75], ⟨126, true, (205067/1000000)⟩⟩, ⟨.polynomial 91, [47, 90, 95, 37, 101, 48, 57], ⟨26, true, (126011/1000000)⟩⟩, ⟨.polynomial 62, [12, 91, 52, 38, 102, 25, 58], ⟨56, true, (106473/500000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (106473/500000)⟩, ⟨26, true, (126011/1000000)⟩, ⟨126, true, (205067/1000000)⟩, ⟨47, true, (23311/100000)⟩, ⟨169, true, (84661/500000)⟩, ⟨279, true, (186489/1000000)⟩, ⟨129, true, (24849/200000)⟩, ⟨179, true, (6519/62500)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [103, 45, 34, 39, 48, 92, 59], ⟨69, true, (3081/10000)⟩⟩, ⟨.polynomial 92, [98, 22, 41, 51, 42, 93, 60], ⟨268, true, (26371/200000)⟩⟩, ⟨.polynomial 102, [98, 47, 22, 52, 24, 94, 69], ⟨269, true, (176937/1000000)⟩⟩, ⟨.polynomial 98, [28, 94, 46, 21, 51, 38, 75], ⟨346, true, (170173/1000000)⟩⟩, ⟨.polynomial 93, [43, 38, 49, 107, 105, 0, 81], ⟨146, true, (118461/500000)⟩⟩, ⟨.polynomial 94, [61, 48, 43, 93, 57, 91, 68], ⟨578, true, (152861/1000000)⟩⟩, ⟨.polynomial 99, [55, 90, 33, 108, 25, 95, 82], ⟨257, true, (129907/1000000)⟩⟩, ⟨.polynomial 70, [102, 90, 97, 42, 33, 47, 66], ⟨568, true, (124367/500000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (124367/500000)⟩, ⟨257, true, (129907/1000000)⟩, ⟨578, true, (152861/1000000)⟩, ⟨146, true, (118461/500000)⟩, ⟨346, true, (170173/1000000)⟩, ⟨269, true, (176937/1000000)⟩, ⟨268, true, (26371/200000)⟩, ⟨69, true, (3081/10000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [22, 99, 29, 42, 101, 12, 67], ⟨689, true, (209093/1000000)⟩⟩, ⟨.polynomial 24, [113, 16, 33, 60, 48, 93, 76], ⟨79, true, (91251/500000)⟩⟩, ⟨.polynomial 25, [36, 92, 31, 94, 27, 17, 71], ⟨379, true, (137039/1000000)⟩⟩, ⟨.polynomial 103, [57, 2, 107, 54, 108, 53, 79], ⟨456, true, (155671/1000000)⟩⟩, ⟨.polynomial 100, [118, 92, 51], ⟨123, true, (54881/200000)⟩⟩, ⟨.polynomial 95, [14, 116, 110], ⟨24, true, (312011/1000000)⟩⟩, ⟨.polynomial 26, [32, 117, 10], ⟨34, true, (417247/1000000)⟩⟩, ⟨.polynomial 72, [18, 5, 101], ⟨49, true, (127153/250000)⟩⟩]
def state52 : List Endpoint := [⟨49, true, (127153/250000)⟩, ⟨34, true, (417247/1000000)⟩, ⟨24, true, (312011/1000000)⟩, ⟨123, true, (54881/200000)⟩, ⟨456, true, (155671/1000000)⟩, ⟨379, true, (137039/1000000)⟩, ⟨79, true, (91251/500000)⟩, ⟨689, true, (209093/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [118, 26, 101], ⟨15, true, (401911/1000000)⟩⟩, ⟨.polynomial 96, [119, 7, 101], ⟨59, true, (184251/500000)⟩⟩, ⟨.polynomial 83, [29, 118, 101], ⟨18, true, (198359/500000)⟩⟩, ⟨.polynomial 74, [119, 18, 10], ⟨89, true, (610193/1000000)⟩⟩, ⟨.polynomial 75, [117, 116, 8], ⟨245, true, (341671/1000000)⟩⟩, ⟨.polynomial 30, [33, 10, 105], ⟨359, true, (424693/1000000)⟩⟩, ⟨.polynomial 31, [114, 113, 26], ⟨139, true, (177661/500000)⟩⟩, ⟨.polynomial 84, [110, 109, 30], ⟨149, true, (4536/15625)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (4536/15625)⟩, ⟨139, true, (177661/500000)⟩, ⟨359, true, (424693/1000000)⟩, ⟨245, true, (341671/1000000)⟩, ⟨89, true, (610193/1000000)⟩, ⟨18, true, (198359/500000)⟩, ⟨59, true, (184251/500000)⟩, ⟨15, true, (401911/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨149, true, (4536/15625)⟩, ⟨139, true, (177661/500000)⟩, ⟨359, true, (424693/1000000)⟩, ⟨245, true, (341671/1000000)⟩, ⟨89, true, (610193/1000000)⟩, ⟨18, true, (198359/500000)⟩, ⟨59, true, (184251/500000)⟩, ⟨15, true, (401911/1000000)⟩, ⟨49, true, (127153/250000)⟩, ⟨34, true, (417247/1000000)⟩, ⟨24, true, (312011/1000000)⟩, ⟨123, true, (54881/200000)⟩, ⟨456, true, (155671/1000000)⟩, ⟨379, true, (137039/1000000)⟩, ⟨79, true, (91251/500000)⟩, ⟨568, true, (124367/500000)⟩, ⟨257, true, (129907/1000000)⟩, ⟨578, true, (152861/1000000)⟩, ⟨146, true, (118461/500000)⟩, ⟨346, true, (170173/1000000)⟩, ⟨269, true, (176937/1000000)⟩, ⟨268, true, (26371/200000)⟩, ⟨69, true, (3081/10000)⟩, ⟨56, true, (106473/500000)⟩, ⟨26, true, (126011/1000000)⟩, ⟨126, true, (205067/1000000)⟩, ⟨169, true, (84661/500000)⟩, ⟨279, true, (186489/1000000)⟩, ⟨129, true, (24849/200000)⟩, ⟨179, true, (6519/62500)⟩, ⟨478, true, (22359/125000)⟩, ⟨17, true, (215911/1000000)⟩, ⟨16, true, (105359/500000)⟩, ⟨357, true, (97327/500000)⟩, ⟨356, true, (176861/1000000)⟩, ⟨389, true, (59577/250000)⟩, ⟨358, true, (4719/31250)⟩, ⟨36, true, (77037/500000)⟩, ⟨138, true, (18841/62500)⟩, ⟨237, true, (346923/1000000)⟩, ⟨48, true, (9307/25000)⟩, ⟨135, true, (720459/1000000)⟩, ⟨249, true, (725249/1000000)⟩, ⟨137, true, (14863/40000)⟩, ⟨378, true, (3321/20000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (160727/1000000)⟩, ⟨469, true, (178529/500000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 39, 40, 41, 42, 45, 47, 49, 50, 51, 52, 53, 54, 55, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [30, 78, 74], ⟨489, true, (45609/125000)⟩⟩, ⟨.polynomial 34, [18, 77, 75], ⟨589, true, (338861/1000000)⟩⟩, ⟨.polynomial 77, [42, 75], ⟨248, true, (92003/500000)⟩⟩, ⟨.polynomial 37, [2, 58], ⟨468, true, (46933/250000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (401911/1000000)⟩⟩, ⟨.polynomial 41, [46], ⟨345, false, (279541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 25, 101, 43, 13, 47, 88], ⟨156, true, (362609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 90, 29, 44, 52, 51, 81], ⟨678, true, (79507/500000)⟩⟩]
def state54 : List Endpoint := [⟨678, true, (79507/500000)⟩, ⟨156, true, (362609/1000000)⟩, ⟨345, false, (279541/1000000)⟩, ⟨13, true, (401911/1000000)⟩, ⟨468, true, (46933/250000)⟩, ⟨248, true, (92003/500000)⟩, ⟨589, true, (338861/1000000)⟩, ⟨489, true, (45609/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 85, 39, 102, 32, 96, 33], ⟨267, true, (56993/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 86, 40, 103, 18, 96, 95], ⟨347, true, (29001/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 86, 24, 104, 20, 13, 52], ⟨247, true, (380141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [77, 87, 25, 105, 106, 23, 58], ⟨467, true, (148933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [77, 87, 104, 44, 26, 41, 86], ⟨679, true, (26389/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [62, 5, 105, 59, 111, 52, 104], ⟨236, true, (31521/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 32, 39, 103, 105, 99, 52], ⟨368, true, (115457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [77, 93, 42, 4, 77], ⟨279, false, (50287/125000)⟩⟩]
def state55 : List Endpoint := [⟨279, false, (50287/125000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨236, true, (31521/250000)⟩, ⟨679, true, (26389/250000)⟩, ⟨467, true, (148933/1000000)⟩, ⟨247, true, (380141/1000000)⟩, ⟨347, true, (29001/125000)⟩, ⟨267, true, (56993/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [77, 91, 37, 41, 58, 16, 15], ⟨469, true, (179283/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [76, 10, 101, 51, 12, 24], ⟨16, true, (212653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [77, 95, 61, 51, 13, 25], ⟨17, true, (108419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [78, 96, 62, 52, 13, 70], ⟨347, false, (226317/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [78, 46, 103, 104, 61, 22], ⟨356, true, (44219/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [78, 98, 100, 102, 30, 117, 16], ⟨37, true, (22333/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 51, 100, 101, 117, 4, 44], ⟨67, true, (162279/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [79, 52, 101, 102, 63, 28, 27], ⟨78, true, (17063/40000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (17063/40000)⟩, ⟨67, true, (162279/1000000)⟩, ⟨37, true, (22333/50000)⟩, ⟨356, true, (44219/250000)⟩, ⟨347, false, (226317/500000)⟩, ⟨17, true, (108419/500000)⟩, ⟨16, true, (212653/1000000)⟩, ⟨469, true, (179283/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [80, 53, 102, 103, 109, 62, 59], ⟨378, true, (83107/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [80, 12, 103, 13, 67, 45], ⟨279, true, (187273/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 100, 102, 43, 67, 64, 27], ⟨137, true, (46547/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [79, 101, 103, 44, 6, 12, 110], ⟨367, true, (53929/500000)⟩⟩, ⟨.polynomial 43, [19, 15], ⟨249, true, (90799/125000)⟩⟩, ⟨.polynomial 44, [1, 77], ⟨135, true, (360231/500000)⟩⟩, ⟨.polynomial 46, [125, 122, 26], ⟨48, true, (93433/250000)⟩⟩, ⟨.polynomial 47, [125, 12, 108], ⟨15, true, (201419/500000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (201419/500000)⟩, ⟨48, true, (93433/250000)⟩, ⟨135, true, (360231/500000)⟩, ⟨249, true, (90799/125000)⟩, ⟨367, true, (53929/500000)⟩, ⟨137, true, (46547/125000)⟩, ⟨279, true, (187273/1000000)⟩, ⟨378, true, (83107/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨15, true, (201419/500000)⟩, ⟨48, true, (93433/250000)⟩, ⟨135, true, (360231/500000)⟩, ⟨249, true, (90799/125000)⟩, ⟨367, true, (53929/500000)⟩, ⟨137, true, (46547/125000)⟩, ⟨279, true, (187273/1000000)⟩, ⟨378, true, (83107/500000)⟩, ⟨78, true, (17063/40000)⟩, ⟨67, true, (162279/1000000)⟩, ⟨37, true, (22333/50000)⟩, ⟨347, false, (226317/500000)⟩, ⟨469, true, (179283/500000)⟩, ⟨279, false, (50287/125000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨236, true, (31521/250000)⟩, ⟨679, true, (26389/250000)⟩, ⟨247, true, (380141/1000000)⟩, ⟨347, true, (29001/125000)⟩, ⟨267, true, (56993/500000)⟩, ⟨678, true, (79507/500000)⟩, ⟨156, true, (362609/1000000)⟩, ⟨13, true, (401911/1000000)⟩, ⟨468, true, (46933/250000)⟩, ⟨248, true, (92003/500000)⟩, ⟨589, true, (338861/1000000)⟩, ⟨489, true, (45609/125000)⟩, ⟨149, true, (4536/15625)⟩, ⟨139, true, (177661/500000)⟩, ⟨359, true, (424693/1000000)⟩, ⟨245, true, (341671/1000000)⟩, ⟨59, true, (184251/500000)⟩, ⟨49, true, (127153/250000)⟩, ⟨24, true, (312011/1000000)⟩, ⟨123, true, (54881/200000)⟩, ⟨456, true, (155671/1000000)⟩, ⟨379, true, (137039/1000000)⟩, ⟨568, true, (124367/500000)⟩, ⟨257, true, (129907/1000000)⟩, ⟨269, true, (176937/1000000)⟩, ⟨268, true, (26371/200000)⟩, ⟨56, true, (106473/500000)⟩, ⟨26, true, (126011/1000000)⟩, ⟨129, true, (24849/200000)⟩, ⟨357, true, (97327/500000)⟩, ⟨358, true, (4719/31250)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 40, 42, 43, 44, 45, 47, 48, 52, 53, 55, 56, 60, 65, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [15, 19, 4], ⟨237, true, (43491/125000)⟩⟩, ⟨.polynomial 101, [39, 7, 74], ⟨259, true, (20509/50000)⟩⟩, ⟨.polynomial 86, [21, 42, 22], ⟨278, true, (80971/200000)⟩⟩, ⟨.polynomial 1, [21, 39, 78], ⟨349, true, (462047/1000000)⟩⟩, ⟨.polynomial 51, [85, 18, 76], ⟨138, true, (301457/1000000)⟩⟩, ⟨.polynomial 54, [51, 78, 21], ⟨569, true, (30431/100000)⟩⟩, ⟨.polynomial 4, [39, 49, 100, 9, 66], ⟨29, true, (3079/25000)⟩⟩, ⟨.polynomial 88, [29, 11, 17, 88, 55], ⟨36, true, (77569/500000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (77569/500000)⟩, ⟨29, true, (3079/25000)⟩, ⟨569, true, (30431/100000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨349, true, (462047/1000000)⟩, ⟨278, true, (80971/200000)⟩, ⟨259, true, (20509/50000)⟩, ⟨237, true, (43491/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 7, [90, 36, 4, 3, 57], ⟨389, true, (119509/500000)⟩⟩, ⟨.polynomial 8, [11, 89, 38, 90, 64], ⟨356, true, (176877/1000000)⟩⟩, ⟨.polynomial 10, [97, 36, 34, 37, 69], ⟨148, true, (74139/250000)⟩⟩, ⟨.polynomial 89, [104, 90, 11, 95, 67], ⟨45, true, (13377/50000)⟩⟩, ⟨.polynomial 79, [34, 33, 12, 93, 68], ⟨16, true, (212753/1000000)⟩⟩, ⟨.polynomial 56, [35, 87, 13, 18, 69], ⟨17, true, (54403/250000)⟩⟩, ⟨.polynomial 90, [31, 85, 11, 89, 27], ⟨478, true, (181469/1000000)⟩⟩, ⟨.polynomial 80, [20, 90, 51, 91, 26], ⟨179, true, (52333/500000)⟩⟩]
def state59 : List Endpoint := [⟨179, true, (52333/500000)⟩, ⟨478, true, (181469/1000000)⟩, ⟨17, true, (54403/250000)⟩, ⟨16, true, (212753/1000000)⟩, ⟨45, true, (13377/50000)⟩, ⟨148, true, (74139/250000)⟩, ⟨356, true, (176877/1000000)⟩, ⟨389, true, (119509/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 14, [9, 43, 106, 19, 81], ⟨129, true, (12469/100000)⟩⟩, ⟨.polynomial 58, [20, 33, 56, 92, 70], ⟨279, true, (46879/250000)⟩⟩, ⟨.polynomial 97, [99, 49, 98, 18, 46, 59, 85], ⟨169, true, (21397/125000)⟩⟩, ⟨.polynomial 59, [103, 5, 98, 29, 102, 110, 75], ⟨47, true, (9371/40000)⟩⟩, ⟨.polynomial 60, [22, 62, 20, 35, 42, 105, 87], ⟨126, true, (207823/1000000)⟩⟩, ⟨.polynomial 91, [54, 102, 107, 43, 113, 55, 70], ⟨26, true, (127481/1000000)⟩⟩, ⟨.polynomial 62, [10, 103, 57, 44, 114, 24, 71], ⟨56, true, (26777/125000)⟩⟩, ⟨.polynomial 64, [115, 51, 35, 45, 55, 104, 72], ⟨69, true, (155657/500000)⟩⟩]
def state60 : List Endpoint := [⟨69, true, (155657/500000)⟩, ⟨56, true, (26777/125000)⟩, ⟨26, true, (127481/1000000)⟩, ⟨126, true, (207823/1000000)⟩, ⟨47, true, (9371/40000)⟩, ⟨169, true, (21397/125000)⟩, ⟨279, true, (46879/250000)⟩, ⟨129, true, (12469/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 92, [110, 19, 47, 58, 48, 105, 73], ⟨268, true, (134067/1000000)⟩⟩, ⟨.polynomial 102, [110, 53, 19, 59, 23, 106, 81], ⟨269, true, (3593/20000)⟩⟩, ⟨.polynomial 98, [27, 106, 52, 18, 58, 40, 87], ⟨346, true, (171773/1000000)⟩⟩, ⟨.polynomial 93, [49, 39, 55, 119, 117, 0, 93], ⟨146, true, (239541/1000000)⟩⟩, ⟨.polynomial 94, [74, 54, 48, 105, 65, 103, 81], ⟨578, true, (77023/500000)⟩⟩, ⟨.polynomial 99, [62, 102, 32, 120, 22, 107, 94], ⟨257, true, (8149/62500)⟩⟩, ⟨.polynomial 70, [114, 102, 109, 44, 32, 53, 79], ⟨568, true, (125093/500000)⟩⟩, ⟨.polynomial 71, [20, 111, 26, 43, 113, 12, 80], ⟨689, true, (210251/1000000)⟩⟩]
def state61 : List Endpoint := [⟨689, true, (210251/1000000)⟩, ⟨568, true, (125093/500000)⟩, ⟨257, true, (8149/62500)⟩, ⟨578, true, (77023/500000)⟩, ⟨146, true, (239541/1000000)⟩, ⟨346, true, (171773/1000000)⟩, ⟨269, true, (3593/20000)⟩, ⟨268, true, (134067/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨689, true, (210251/1000000)⟩, ⟨568, true, (125093/500000)⟩, ⟨257, true, (8149/62500)⟩, ⟨578, true, (77023/500000)⟩, ⟨146, true, (239541/1000000)⟩, ⟨346, true, (171773/1000000)⟩, ⟨269, true, (3593/20000)⟩, ⟨268, true, (134067/1000000)⟩, ⟨69, true, (155657/500000)⟩, ⟨56, true, (26777/125000)⟩, ⟨26, true, (127481/1000000)⟩, ⟨126, true, (207823/1000000)⟩, ⟨47, true, (9371/40000)⟩, ⟨169, true, (21397/125000)⟩, ⟨279, true, (46879/250000)⟩, ⟨129, true, (12469/100000)⟩, ⟨179, true, (52333/500000)⟩, ⟨478, true, (181469/1000000)⟩, ⟨17, true, (54403/250000)⟩, ⟨16, true, (212753/1000000)⟩, ⟨356, true, (176877/1000000)⟩, ⟨389, true, (119509/500000)⟩, ⟨36, true, (77569/500000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨237, true, (43491/125000)⟩, ⟨15, true, (201419/500000)⟩, ⟨48, true, (93433/250000)⟩, ⟨135, true, (360231/500000)⟩, ⟨249, true, (90799/125000)⟩, ⟨137, true, (46547/125000)⟩, ⟨378, true, (83107/500000)⟩, ⟨78, true, (17063/40000)⟩, ⟨67, true, (162279/1000000)⟩, ⟨469, true, (179283/500000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨13, true, (401911/1000000)⟩, ⟨589, true, (338861/1000000)⟩, ⟨489, true, (45609/125000)⟩, ⟨245, true, (341671/1000000)⟩, ⟨379, true, (137039/1000000)⟩, ⟨357, true, (97327/500000)⟩, ⟨358, true, (4719/31250)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 27, 31, 32, 33, 34, 35, 37, 39, 40, 41, 44, 46, 54, 57, 58, 62, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 24, [88, 16, 25, 39, 35, 69, 52], ⟨79, true, (36701/200000)⟩⟩, ⟨.polynomial 25, [28, 68, 24, 70, 42, 17, 48], ⟨379, true, (137107/1000000)⟩⟩, ⟨.polynomial 103, [40, 2, 82, 39, 83, 38, 55], ⟨456, true, (156817/1000000)⟩⟩, ⟨.polynomial 100, [93, 68, 38], ⟨123, true, (13871/50000)⟩⟩, ⟨.polynomial 95, [14, 91, 85], ⟨24, true, (313481/1000000)⟩⟩, ⟨.polynomial 26, [27, 92, 10], ⟨34, true, (419911/1000000)⟩⟩, ⟨.polynomial 72, [18, 5, 77], ⟨49, true, (25539/50000)⟩⟩, ⟨.polynomial 28, [93, 25, 77], ⟨15, true, (100903/250000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (100903/250000)⟩, ⟨49, true, (25539/50000)⟩, ⟨34, true, (419911/1000000)⟩, ⟨24, true, (313481/1000000)⟩, ⟨123, true, (13871/50000)⟩, ⟨456, true, (156817/1000000)⟩, ⟨379, true, (137107/1000000)⟩, ⟨79, true, (36701/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 96, [94, 7, 77], ⟨59, true, (73901/200000)⟩⟩, ⟨.polynomial 83, [28, 93, 77], ⟨18, true, (398753/1000000)⟩⟩, ⟨.polynomial 74, [94, 18, 10], ⟨89, true, (122913/200000)⟩⟩, ⟨.polynomial 75, [92, 91, 8], ⟨245, true, (342817/1000000)⟩⟩, ⟨.polynomial 104, [17, 89, 16], ⟨134, true, (252157/500000)⟩⟩, ⟨.polynomial 30, [53, 11, 82], ⟨359, true, (424761/1000000)⟩⟩, ⟨.polynomial 31, [91, 90, 27], ⟨139, true, (44647/125000)⟩⟩, ⟨.polynomial 84, [87, 86, 31], ⟨149, true, (145333/500000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (145333/500000)⟩, ⟨139, true, (44647/125000)⟩, ⟨359, true, (424761/1000000)⟩, ⟨134, true, (252157/500000)⟩, ⟨245, true, (342817/1000000)⟩, ⟨89, true, (122913/200000)⟩, ⟨18, true, (398753/1000000)⟩, ⟨59, true, (73901/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 33, [33, 87, 83], ⟨489, true, (367469/1000000)⟩⟩, ⟨.polynomial 34, [20, 86, 84], ⟨589, true, (170023/500000)⟩⟩, ⟨.polynomial 77, [44, 84], ⟨248, true, (184723/1000000)⟩⟩, ⟨.polynomial 37, [2, 68], ⟨468, true, (47267/250000)⟩⟩, ⟨.polynomial 39, [12], ⟨13, true, (100903/250000)⟩⟩, ⟨.polynomial 40, [8], ⟨145, false, (247843/500000)⟩⟩, ⟨.polynomial 41, [49], ⟨345, false, (139769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [87, 28, 110, 45, 15, 50, 98], ⟨156, true, (363269/1000000)⟩⟩]
def state64 : List Endpoint := [⟨156, true, (363269/1000000)⟩, ⟨345, false, (139769/500000)⟩, ⟨145, false, (247843/500000)⟩, ⟨13, true, (100903/250000)⟩, ⟨468, true, (47267/250000)⟩, ⟨248, true, (184723/1000000)⟩, ⟨589, true, (170023/500000)⟩, ⟨489, true, (367469/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 100, 32, 46, 55, 54, 91], ⟨678, true, (79873/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 95, 43, 111, 35, 105, 36], ⟨267, true, (114597/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 96, 44, 112, 20, 105, 13], ⟨347, true, (46483/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [86, 96, 26, 113, 22, 15, 55], ⟨247, true, (381517/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [87, 97, 27, 114, 115, 25, 61], ⟨467, true, (5983/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [87, 97, 113, 48, 28, 45, 96], ⟨679, true, (52863/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [73, 5, 114, 62, 120, 54, 113], ⟨236, true, (25243/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [86, 102, 45, 3, 86], ⟨279, false, (10023/25000)⟩⟩]
def state65 : List Endpoint := [⟨279, false, (10023/25000)⟩, ⟨236, true, (25243/200000)⟩, ⟨679, true, (52863/500000)⟩, ⟨467, true, (5983/40000)⟩, ⟨247, true, (381517/1000000)⟩, ⟨347, true, (46483/200000)⟩, ⟨267, true, (114597/1000000)⟩, ⟨678, true, (79873/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [86, 100, 39, 43, 60, 16, 15], ⟨469, true, (359837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [85, 9, 110, 53, 12, 25], ⟨16, true, (106931/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [86, 104, 63, 74, 13, 26], ⟨17, true, (218131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [87, 105, 64, 75, 12, 80], ⟨347, false, (452223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 106, 108, 110, 30, 124, 15], ⟨37, true, (112059/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [87, 53, 108, 109, 124, 3, 45], ⟨67, true, (81597/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [88, 54, 109, 110, 64, 28, 27], ⟨78, true, (26797/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [89, 55, 110, 111, 117, 62, 60], ⟨378, true, (166361/1000000)⟩⟩]
def state66 : List Endpoint := [⟨378, true, (166361/1000000)⟩, ⟨78, true, (26797/62500)⟩, ⟨67, true, (81597/500000)⟩, ⟨37, true, (112059/250000)⟩, ⟨347, false, (452223/1000000)⟩, ⟨17, true, (218131/1000000)⟩, ⟨16, true, (106931/500000)⟩, ⟨469, true, (359837/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨378, true, (166361/1000000)⟩, ⟨78, true, (26797/62500)⟩, ⟨67, true, (81597/500000)⟩, ⟨37, true, (112059/250000)⟩, ⟨347, false, (452223/1000000)⟩, ⟨17, true, (218131/1000000)⟩, ⟨469, true, (359837/1000000)⟩, ⟨279, false, (10023/25000)⟩, ⟨236, true, (25243/200000)⟩, ⟨679, true, (52863/500000)⟩, ⟨467, true, (5983/40000)⟩, ⟨247, true, (381517/1000000)⟩, ⟨347, true, (46483/200000)⟩, ⟨267, true, (114597/1000000)⟩, ⟨678, true, (79873/500000)⟩, ⟨156, true, (363269/1000000)⟩, ⟨13, true, (100903/250000)⟩, ⟨468, true, (47267/250000)⟩, ⟨248, true, (184723/1000000)⟩, ⟨589, true, (170023/500000)⟩, ⟨489, true, (367469/1000000)⟩, ⟨149, true, (145333/500000)⟩, ⟨139, true, (44647/125000)⟩, ⟨359, true, (424761/1000000)⟩, ⟨134, true, (252157/500000)⟩, ⟨245, true, (342817/1000000)⟩, ⟨59, true, (73901/200000)⟩, ⟨49, true, (25539/50000)⟩, ⟨24, true, (313481/1000000)⟩, ⟨123, true, (13871/50000)⟩, ⟨456, true, (156817/1000000)⟩, ⟨379, true, (137107/1000000)⟩, ⟨568, true, (125093/500000)⟩, ⟨257, true, (8149/62500)⟩, ⟨578, true, (77023/500000)⟩, ⟨346, true, (171773/1000000)⟩, ⟨269, true, (3593/20000)⟩, ⟨268, true, (134067/1000000)⟩, ⟨56, true, (26777/125000)⟩, ⟨26, true, (127481/1000000)⟩, ⟨129, true, (12469/100000)⟩, ⟨478, true, (181469/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨135, true, (360231/500000)⟩, ⟨249, true, (90799/125000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 35, 36, 37, 38, 41, 42, 43, 45, 46, 47, 49, 50, 55, 57, 63, 67, 68, 74, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [53, 9, 74, 10, 44, 36], ⟨279, true, (11767/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [53, 71, 75, 42, 36, 46, 80], ⟨367, true, (108023/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 72, 74, 36, 45, 44, 24], ⟨137, true, (186451/500000)⟩⟩, ⟨.polynomial 43, [16, 12], ⟨249, true, (727173/1000000)⟩⟩, ⟨.polynomial 44, [2, 50], ⟨135, true, (720627/1000000)⟩⟩, ⟨.polynomial 46, [95, 92, 22], ⟨48, true, (93767/250000)⟩⟩, ⟨.polynomial 47, [95, 11, 79], ⟨15, true, (404131/1000000)⟩⟩, ⟨.polynomial 78, [15, 20, 5], ⟨237, true, (69767/200000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (69767/200000)⟩, ⟨15, true, (404131/1000000)⟩, ⟨48, true, (93767/250000)⟩, ⟨135, true, (720627/1000000)⟩, ⟨249, true, (727173/1000000)⟩, ⟨137, true, (186451/500000)⟩, ⟨367, true, (108023/1000000)⟩, ⟨279, true, (11767/62500)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 101, [41, 7, 80], ⟨259, true, (51457/125000)⟩⟩, ⟨.polynomial 86, [22, 46, 23], ⟨278, true, (40841/100000)⟩⟩, ⟨.polynomial 1, [22, 41, 84], ⟨349, true, (231261/500000)⟩⟩, ⟨.polynomial 54, [57, 83, 20], ⟨569, true, (1903/6250)⟩⟩, ⟨.polynomial 4, [40, 52, 104, 8, 72], ⟨29, true, (61809/500000)⟩⟩, ⟨.polynomial 88, [29, 11, 16, 93, 61], ⟨36, true, (155863/1000000)⟩⟩, ⟨.polynomial 5, [96, 56, 95, 9, 63], ⟨358, true, (15103/100000)⟩⟩, ⟨.polynomial 7, [96, 37, 4, 57, 64], ⟨389, true, (7483/31250)⟩⟩]
def state68 : List Endpoint := [⟨389, true, (7483/31250)⟩, ⟨358, true, (15103/100000)⟩, ⟨36, true, (155863/1000000)⟩, ⟨29, true, (61809/500000)⟩, ⟨569, true, (1903/6250)⟩, ⟨349, true, (231261/500000)⟩, ⟨278, true, (40841/100000)⟩, ⟨259, true, (51457/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 8, [11, 95, 39, 96, 71], ⟨356, true, (11057/62500)⟩⟩, ⟨.polynomial 10, [102, 37, 35, 38, 76], ⟨148, true, (149273/500000)⟩⟩, ⟨.polynomial 89, [109, 96, 11, 100, 74], ⟨45, true, (66937/250000)⟩⟩, ⟨.polynomial 11, [110, 92, 108, 14, 82], ⟨357, true, (97339/500000)⟩⟩, ⟨.polynomial 79, [36, 35, 13, 100, 76], ⟨16, true, (106959/500000)⟩⟩, ⟨.polynomial 56, [37, 94, 14, 18, 77], ⟨17, true, (109301/500000)⟩⟩, ⟨.polynomial 90, [33, 92, 12, 96, 29], ⟨478, true, (45809/250000)⟩⟩, ⟨.polynomial 80, [20, 97, 54, 98, 27], ⟨179, true, (104883/1000000)⟩⟩]
def state69 : List Endpoint := [⟨179, true, (104883/1000000)⟩, ⟨478, true, (45809/250000)⟩, ⟨17, true, (109301/500000)⟩, ⟨16, true, (106959/500000)⟩, ⟨357, true, (97339/500000)⟩, ⟨45, true, (66937/250000)⟩, ⟨148, true, (149273/500000)⟩, ⟨356, true, (11057/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [20, 33, 60, 98, 77], ⟨279, true, (188439/1000000)⟩⟩, ⟨.polynomial 97, [105, 51, 104, 18, 47, 63, 91], ⟨169, true, (172409/1000000)⟩⟩, ⟨.polynomial 59, [108, 4, 104, 29, 50, 115, 82], ⟨47, true, (117481/500000)⟩⟩, ⟨.polynomial 60, [22, 66, 20, 35, 43, 110, 93], ⟨126, true, (26189/125000)⟩⟩, ⟨.polynomial 91, [56, 108, 112, 44, 118, 57, 77], ⟨26, true, (128279/1000000)⟩⟩, ⟨.polynomial 62, [10, 109, 59, 45, 119, 24, 78], ⟨56, true, (215273/1000000)⟩⟩, ⟨.polynomial 64, [120, 52, 36, 46, 57, 110, 79], ⟨69, true, (31339/100000)⟩⟩, ⟨.polynomial 92, [115, 73, 48, 60, 49, 111, 80], ⟨268, true, (135459/1000000)⟩⟩]
def state70 : List Endpoint := [⟨268, true, (135459/1000000)⟩, ⟨69, true, (31339/100000)⟩, ⟨56, true, (215273/1000000)⟩, ⟨26, true, (128279/1000000)⟩, ⟨126, true, (26189/125000)⟩, ⟨47, true, (117481/500000)⟩, ⟨169, true, (172409/1000000)⟩, ⟨279, true, (188439/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨268, true, (135459/1000000)⟩, ⟨69, true, (31339/100000)⟩, ⟨56, true, (215273/1000000)⟩, ⟨26, true, (128279/1000000)⟩, ⟨126, true, (26189/125000)⟩, ⟨47, true, (117481/500000)⟩, ⟨169, true, (172409/1000000)⟩, ⟨279, true, (188439/1000000)⟩, ⟨179, true, (104883/1000000)⟩, ⟨478, true, (45809/250000)⟩, ⟨17, true, (109301/500000)⟩, ⟨16, true, (106959/500000)⟩, ⟨357, true, (97339/500000)⟩, ⟨148, true, (149273/500000)⟩, ⟨356, true, (11057/62500)⟩, ⟨389, true, (7483/31250)⟩, ⟨358, true, (15103/100000)⟩, ⟨36, true, (155863/1000000)⟩, ⟨29, true, (61809/500000)⟩, ⟨569, true, (1903/6250)⟩, ⟨259, true, (51457/125000)⟩, ⟨237, true, (69767/200000)⟩, ⟨15, true, (404131/1000000)⟩, ⟨48, true, (93767/250000)⟩, ⟨135, true, (720627/1000000)⟩, ⟨249, true, (727173/1000000)⟩, ⟨137, true, (186451/500000)⟩, ⟨378, true, (166361/1000000)⟩, ⟨78, true, (26797/62500)⟩, ⟨67, true, (81597/500000)⟩, ⟨469, true, (359837/1000000)⟩, ⟨678, true, (79873/500000)⟩, ⟨13, true, (100903/250000)⟩, ⟨468, true, (47267/250000)⟩, ⟨589, true, (170023/500000)⟩, ⟨489, true, (367469/1000000)⟩, ⟨139, true, (44647/125000)⟩, ⟨245, true, (342817/1000000)⟩, ⟨49, true, (25539/50000)⟩, ⟨24, true, (313481/1000000)⟩, ⟨123, true, (13871/50000)⟩, ⟨379, true, (137107/1000000)⟩, ⟨568, true, (125093/500000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 38, 46, 48, 49, 51, 52, 54, 57, 59, 60, 61, 63, 64, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 102, [80, 36, 19, 40, 20, 77, 54], ⟨269, true, (18113/100000)⟩⟩, ⟨.polynomial 98, [24, 77, 36, 18, 39, 45, 59], ⟨346, true, (21621/125000)⟩⟩, ⟨.polynomial 93, [34, 32, 38, 89, 87, 0, 64], ⟨146, true, (48257/200000)⟩⟩, ⟨.polynomial 94, [48, 38, 34, 76, 45, 74, 55], ⟨578, true, (2422/15625)⟩⟩, ⟨.polynomial 99, [43, 73, 29, 90, 22, 78, 65], ⟨257, true, (2042/15625)⟩⟩, ⟨.polynomial 70, [84, 73, 80, 49, 29, 38, 53], ⟨568, true, (62891/250000)⟩⟩, ⟨.polynomial 71, [19, 82, 49, 36, 84, 12, 54], ⟨689, true, (105599/500000)⟩⟩, ⟨.polynomial 24, [95, 15, 29, 48, 39, 76, 61], ⟨79, true, (46021/250000)⟩⟩]
def state71 : List Endpoint := [⟨79, true, (46021/250000)⟩, ⟨689, true, (105599/500000)⟩, ⟨568, true, (62891/250000)⟩, ⟨257, true, (2042/15625)⟩, ⟨578, true, (2422/15625)⟩, ⟨146, true, (48257/200000)⟩, ⟨346, true, (21621/125000)⟩, ⟨269, true, (18113/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 25, [32, 75, 51, 77, 24, 16, 58], ⟨379, true, (137169/1000000)⟩⟩, ⟨.polynomial 103, [46, 2, 89, 44, 90, 43, 64], ⟨456, true, (31573/200000)⟩⟩, ⟨.polynomial 100, [100, 75, 42], ⟨123, true, (279121/1000000)⟩⟩, ⟨.polynomial 95, [14, 98, 92], ⟨24, true, (314279/1000000)⟩⟩, ⟨.polynomial 26, [29, 99, 10], ⟨34, true, (421831/1000000)⟩⟩, ⟨.polynomial 72, [18, 5, 84], ⟨49, true, (256023/500000)⟩⟩, ⟨.polynomial 28, [100, 24, 84], ⟨15, true, (202301/500000)⟩⟩, ⟨.polynomial 96, [101, 7, 84], ⟨59, true, (92521/250000)⟩⟩]
def state72 : List Endpoint := [⟨59, true, (92521/250000)⟩, ⟨15, true, (202301/500000)⟩, ⟨49, true, (256023/500000)⟩, ⟨34, true, (421831/1000000)⟩, ⟨24, true, (314279/1000000)⟩, ⟨123, true, (279121/1000000)⟩, ⟨456, true, (31573/200000)⟩, ⟨379, true, (137169/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 83, [27, 100, 84], ⟨18, true, (199959/500000)⟩⟩, ⟨.polynomial 74, [101, 18, 10], ⟨89, true, (154397/250000)⟩⟩, ⟨.polynomial 75, [99, 98, 8], ⟨245, true, (68773/200000)⟩⟩, ⟨.polynomial 104, [17, 96, 16], ⟨134, true, (507253/1000000)⟩⟩, ⟨.polynomial 31, [97, 96, 26], ⟨139, true, (358409/1000000)⟩⟩, ⟨.polynomial 84, [93, 92, 29], ⟨149, true, (290883/1000000)⟩⟩, ⟨.polynomial 33, [31, 93, 89], ⟨489, true, (92309/250000)⟩⟩, ⟨.polynomial 34, [19, 92, 90], ⟨589, true, (21313/62500)⟩⟩]
def state73 : List Endpoint := [⟨589, true, (21313/62500)⟩, ⟨489, true, (92309/250000)⟩, ⟨149, true, (290883/1000000)⟩, ⟨139, true, (358409/1000000)⟩, ⟨134, true, (507253/1000000)⟩, ⟨245, true, (68773/200000)⟩, ⟨89, true, (154397/250000)⟩, ⟨18, true, (199959/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 77, [47, 90], ⟨248, true, (23173/125000)⟩⟩, ⟨.polynomial 37, [2, 77], ⟨468, true, (189977/1000000)⟩⟩, ⟨.polynomial 39, [11], ⟨13, true, (202301/500000)⟩⟩, ⟨.polynomial 40, [7], ⟨145, false, (492747/1000000)⟩⟩, ⟨.polynomial 41, [52], ⟨345, false, (279373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [93, 27, 116, 46, 14, 53, 104], ⟨156, true, (181861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [94, 28, 117, 47, 116, 42, 104], ⟨567, true, (105757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 107, 32, 48, 59, 58, 98], ⟨678, true, (160243/1000000)⟩⟩]
def state74 : List Endpoint := [⟨678, true, (160243/1000000)⟩, ⟨567, true, (105757/1000000)⟩, ⟨156, true, (181861/500000)⟩, ⟨345, false, (279373/1000000)⟩, ⟨145, false, (492747/1000000)⟩, ⟨13, true, (202301/500000)⟩, ⟨468, true, (189977/1000000)⟩, ⟨248, true, (23173/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 102, 42, 118, 35, 112, 36], ⟨267, true, (114957/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [92, 102, 25, 119, 21, 14, 58], ⟨247, true, (382411/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [93, 103, 26, 120, 121, 24, 64], ⟨467, true, (37529/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [81, 3, 119, 64, 125, 56, 118], ⟨236, true, (63167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [93, 107, 43, 2, 93], ⟨279, false, (200013/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [93, 105, 37, 41, 62, 15, 14], ⟨469, true, (14427/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [94, 106, 38, 42, 45, 46, 105], ⟨679, true, (1323/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [93, 9, 116, 53, 12, 24], ⟨16, true, (1073/5000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (1073/5000)⟩, ⟨679, true, (1323/12500)⟩, ⟨469, true, (14427/40000)⟩, ⟨279, false, (200013/500000)⟩, ⟨236, true, (63167/500000)⟩, ⟨467, true, (37529/250000)⟩, ⟨247, true, (382411/1000000)⟩, ⟨267, true, (114957/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨16, true, (1073/5000)⟩, ⟨679, true, (1323/12500)⟩, ⟨469, true, (14427/40000)⟩, ⟨279, false, (200013/500000)⟩, ⟨236, true, (63167/500000)⟩, ⟨467, true, (37529/250000)⟩, ⟨247, true, (382411/1000000)⟩, ⟨267, true, (114957/1000000)⟩, ⟨678, true, (160243/1000000)⟩, ⟨567, true, (105757/1000000)⟩, ⟨345, false, (279373/1000000)⟩, ⟨145, false, (492747/1000000)⟩, ⟨13, true, (202301/500000)⟩, ⟨468, true, (189977/1000000)⟩, ⟨248, true, (23173/125000)⟩, ⟨589, true, (21313/62500)⟩, ⟨489, true, (92309/250000)⟩, ⟨149, true, (290883/1000000)⟩, ⟨139, true, (358409/1000000)⟩, ⟨134, true, (507253/1000000)⟩, ⟨245, true, (68773/200000)⟩, ⟨89, true, (154397/250000)⟩, ⟨18, true, (199959/500000)⟩, ⟨59, true, (92521/250000)⟩, ⟨15, true, (202301/500000)⟩, ⟨49, true, (256023/500000)⟩, ⟨34, true, (421831/1000000)⟩, ⟨24, true, (314279/1000000)⟩, ⟨123, true, (279121/1000000)⟩, ⟨379, true, (137169/1000000)⟩, ⟨568, true, (62891/250000)⟩, ⟨257, true, (2042/15625)⟩, ⟨578, true, (2422/15625)⟩, ⟨346, true, (21621/125000)⟩, ⟨269, true, (18113/100000)⟩, ⟨268, true, (135459/1000000)⟩, ⟨69, true, (31339/100000)⟩, ⟨56, true, (215273/1000000)⟩, ⟨26, true, (128279/1000000)⟩, ⟨179, true, (104883/1000000)⟩, ⟨478, true, (45809/250000)⟩, ⟨357, true, (97339/500000)⟩, ⟨389, true, (7483/31250)⟩, ⟨48, true, (93767/250000)⟩, ⟨135, true, (720627/1000000)⟩, ⟨249, true, (727173/1000000)⟩, ⟨137, true, (186451/500000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 48, 49, 52, 55, 63, 64, 65, 66, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [57, 72, 46, 41, 12, 24], ⟨17, true, (218913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [58, 73, 47, 42, 11, 52], ⟨347, false, (451881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 74, 76, 78, 28, 92, 14], ⟨37, true, (449481/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 42, 76, 77, 92, 3, 39], ⟨67, true, (163777/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 43, 77, 78, 47, 26, 25], ⟨78, true, (215201/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [61, 44, 78, 79, 85, 52, 47], ⟨378, true, (166451/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [61, 7, 79, 11, 51, 40], ⟨279, true, (188883/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [61, 76, 80, 47, 40, 55, 85], ⟨367, true, (541/5000)⟩⟩]
def state76 : List Endpoint := [⟨367, true, (541/5000)⟩, ⟨279, true, (188883/1000000)⟩, ⟨378, true, (166451/1000000)⟩, ⟨78, true, (215201/500000)⟩, ⟨67, true, (163777/1000000)⟩, ⟨37, true, (449481/1000000)⟩, ⟨347, false, (451881/1000000)⟩, ⟨17, true, (218913/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 77, 79, 40, 52, 55, 26], ⟨137, true, (93323/250000)⟩⟩, ⟨.polynomial 43, [16, 10], ⟨249, true, (727647/1000000)⟩⟩, ⟨.polynomial 44, [2, 19], ⟨135, true, (720807/1000000)⟩⟩, ⟨.polynomial 46, [100, 97, 24], ⟨48, true, (375977/1000000)⟩⟩, ⟨.polynomial 47, [100, 11, 84], ⟨15, true, (404913/1000000)⟩⟩, ⟨.polynomial 78, [17, 20, 5], ⟨237, true, (349491/1000000)⟩⟩, ⟨.polynomial 101, [45, 7, 85], ⟨259, true, (412571/1000000)⟩⟩, ⟨.polynomial 86, [22, 50, 23], ⟨278, true, (410659/1000000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (410659/1000000)⟩, ⟨259, true, (412571/1000000)⟩, ⟨237, true, (349491/1000000)⟩, ⟨15, true, (404913/1000000)⟩, ⟨48, true, (375977/1000000)⟩, ⟨135, true, (720807/1000000)⟩, ⟨249, true, (727647/1000000)⟩, ⟨137, true, (93323/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 54, [25, 87, 17], ⟨569, true, (304597/1000000)⟩⟩, ⟨.polynomial 88, [29, 9, 14, 96, 67], ⟨36, true, (156401/1000000)⟩⟩, ⟨.polynomial 5, [99, 65, 98, 7, 69], ⟨358, true, (151053/1000000)⟩⟩, ⟨.polynomial 10, [103, 35, 33, 36, 79], ⟨148, true, (18747/62500)⟩⟩, ⟨.polynomial 11, [110, 92, 108, 9, 83], ⟨357, true, (12169/62500)⟩⟩, ⟨.polynomial 56, [33, 93, 8, 12, 78], ⟨17, true, (219231/1000000)⟩⟩, ⟨.polynomial 90, [28, 91, 6, 95, 25], ⟨478, true, (23047/125000)⟩⟩, ⟨.polynomial 80, [14, 96, 52, 97, 21], ⟨179, true, (3283/31250)⟩⟩]
def state78 : List Endpoint := [⟨179, true, (3283/31250)⟩, ⟨478, true, (23047/125000)⟩, ⟨17, true, (219231/1000000)⟩, ⟨357, true, (12169/62500)⟩, ⟨148, true, (18747/62500)⟩, ⟨358, true, (151053/1000000)⟩, ⟨36, true, (156401/1000000)⟩, ⟨569, true, (304597/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨179, true, (3283/31250)⟩, ⟨478, true, (23047/125000)⟩, ⟨17, true, (219231/1000000)⟩, ⟨357, true, (12169/62500)⟩, ⟨148, true, (18747/62500)⟩, ⟨358, true, (151053/1000000)⟩, ⟨36, true, (156401/1000000)⟩, ⟨569, true, (304597/1000000)⟩, ⟨259, true, (412571/1000000)⟩, ⟨237, true, (349491/1000000)⟩, ⟨15, true, (404913/1000000)⟩, ⟨48, true, (375977/1000000)⟩, ⟨135, true, (720807/1000000)⟩, ⟨249, true, (727647/1000000)⟩, ⟨137, true, (93323/250000)⟩, ⟨378, true, (166451/1000000)⟩, ⟨78, true, (215201/500000)⟩, ⟨67, true, (163777/1000000)⟩, ⟨37, true, (449481/1000000)⟩, ⟨679, true, (1323/12500)⟩, ⟨469, true, (14427/40000)⟩, ⟨236, true, (63167/500000)⟩, ⟨678, true, (160243/1000000)⟩, ⟨567, true, (105757/1000000)⟩, ⟨13, true, (202301/500000)⟩, ⟨468, true, (189977/1000000)⟩, ⟨248, true, (23173/125000)⟩, ⟨589, true, (21313/62500)⟩, ⟨489, true, (92309/250000)⟩, ⟨139, true, (358409/1000000)⟩, ⟨134, true, (507253/1000000)⟩, ⟨245, true, (68773/200000)⟩, ⟨59, true, (92521/250000)⟩, ⟨49, true, (256023/500000)⟩, ⟨24, true, (314279/1000000)⟩, ⟨123, true, (279121/1000000)⟩, ⟨379, true, (137169/1000000)⟩, ⟨568, true, (62891/250000)⟩, ⟨269, true, (18113/100000)⟩, ⟨56, true, (215273/1000000)⟩, ⟨26, true, (128279/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 25, 26, 28, 32, 33, 36, 37, 38, 39, 40, 42, 43, 44, 47, 49, 51, 52, 53, 54, 58, 61, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 58, [13, 19, 38, 66, 49], ⟨279, true, (23623/125000)⟩⟩, ⟨.polynomial 97, [73, 33, 72, 11, 30, 40, 59], ⟨169, true, (173303/1000000)⟩⟩, ⟨.polynomial 59, [76, 4, 72, 20, 32, 82, 52], ⟨47, true, (29473/125000)⟩⟩, ⟨.polynomial 60, [15, 43, 13, 24, 27, 78, 61], ⟨126, true, (52621/250000)⟩⟩, ⟨.polynomial 91, [38, 76, 80, 28, 85, 39, 49], ⟨26, true, (128729/1000000)⟩⟩, ⟨.polynomial 64, [86, 34, 25, 29, 38, 77, 50], ⟨69, true, (314677/1000000)⟩⟩, ⟨.polynomial 92, [82, 47, 31, 41, 32, 78, 51], ⟨268, true, (68171/500000)⟩⟩, ⟨.polynomial 102, [82, 36, 14, 42, 15, 79, 57], ⟨269, true, (182001/1000000)⟩⟩]
def state79 : List Endpoint := [⟨269, true, (182001/1000000)⟩, ⟨268, true, (68171/500000)⟩, ⟨69, true, (314677/1000000)⟩, ⟨26, true, (128729/1000000)⟩, ⟨126, true, (52621/250000)⟩, ⟨47, true, (29473/125000)⟩, ⟨169, true, (173303/1000000)⟩, ⟨279, true, (23623/125000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 98, [19, 79, 36, 14, 41, 50, 62], ⟨346, true, (6951/40000)⟩⟩, ⟨.polynomial 93, [33, 29, 38, 90, 88, 0, 66], ⟨146, true, (242383/1000000)⟩⟩, ⟨.polynomial 94, [33, 38, 32, 78, 47, 76, 59], ⟨578, true, (155737/1000000)⟩⟩, ⟨.polynomial 71, [15, 82, 52, 31, 84, 9, 56], ⟨689, true, (42369/200000)⟩⟩, ⟨.polynomial 24, [94, 12, 22, 48, 36, 76, 62], ⟨79, true, (18447/100000)⟩⟩, ⟨.polynomial 25, [25, 75, 54, 77, 18, 13, 60], ⟨379, true, (5489/40000)⟩⟩, ⟨.polynomial 103, [45, 2, 89, 42, 90, 41, 65], ⟨456, true, (79331/500000)⟩⟩, ⟨.polynomial 100, [99, 75, 39], ⟨123, true, (280111/1000000)⟩⟩]
def state80 : List Endpoint := [⟨123, true, (280111/1000000)⟩, ⟨456, true, (79331/500000)⟩, ⟨379, true, (5489/40000)⟩, ⟨79, true, (18447/100000)⟩, ⟨689, true, (42369/200000)⟩, ⟨578, true, (155737/1000000)⟩, ⟨146, true, (242383/1000000)⟩, ⟨346, true, (6951/40000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨123, true, (280111/1000000)⟩, ⟨456, true, (79331/500000)⟩, ⟨379, true, (5489/40000)⟩, ⟨79, true, (18447/100000)⟩, ⟨578, true, (155737/1000000)⟩, ⟨146, true, (242383/1000000)⟩, ⟨346, true, (6951/40000)⟩, ⟨269, true, (182001/1000000)⟩, ⟨268, true, (68171/500000)⟩, ⟨69, true, (314677/1000000)⟩, ⟨26, true, (128729/1000000)⟩, ⟨126, true, (52621/250000)⟩, ⟨47, true, (29473/125000)⟩, ⟨169, true, (173303/1000000)⟩, ⟨279, true, (23623/125000)⟩, ⟨179, true, (3283/31250)⟩, ⟨478, true, (23047/125000)⟩, ⟨17, true, (219231/1000000)⟩, ⟨357, true, (12169/62500)⟩, ⟨36, true, (156401/1000000)⟩, ⟨237, true, (349491/1000000)⟩, ⟨48, true, (375977/1000000)⟩, ⟨135, true, (720807/1000000)⟩, ⟨249, true, (727647/1000000)⟩, ⟨137, true, (93323/250000)⟩, ⟨378, true, (166451/1000000)⟩, ⟨78, true, (215201/500000)⟩, ⟨67, true, (163777/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 27, 28, 29, 30, 31, 32, 33, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 95, [10, 65, 60], ⟨24, true, (314729/1000000)⟩⟩, ⟨.polynomial 26, [20, 66, 7], ⟨34, true, (52897/125000)⟩⟩, ⟨.polynomial 72, [14, 5, 53], ⟨49, true, (256627/500000)⟩⟩, ⟨.polynomial 28, [67, 20, 53], ⟨15, true, (405231/1000000)⟩⟩, ⟨.polynomial 75, [64, 63, 5], ⟨245, true, (172331/500000)⟩⟩, ⟨.polynomial 104, [11, 61, 10], ⟨134, true, (254579/500000)⟩⟩, ⟨.polynomial 31, [62, 61, 19], ⟨139, true, (359303/1000000)⟩⟩, ⟨.polynomial 33, [23, 58, 54], ⟨489, true, (46297/125000)⟩⟩]
def state81 : List Endpoint := [⟨489, true, (46297/125000)⟩, ⟨139, true, (359303/1000000)⟩, ⟨134, true, (254579/500000)⟩, ⟨245, true, (172331/500000)⟩, ⟨15, true, (405231/1000000)⟩, ⟨49, true, (256627/500000)⟩, ⟨34, true, (52897/125000)⟩, ⟨24, true, (314729/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 77, [29, 54], ⟨248, true, (185833/1000000)⟩⟩, ⟨.polynomial 37, [1, 45], ⟨468, true, (47641/250000)⟩⟩, ⟨.polynomial 39, [6], ⟨13, true, (405231/1000000)⟩⟩, ⟨.polynomial 40, [5], ⟨145, false, (245421/500000)⟩⟩, ⟨.polynomial 41, [34], ⟨345, false, (279193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 19, 78, 32, 77, 31, 66], ⟨567, true, (661/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [57, 69, 23, 33, 40, 39, 61], ⟨678, true, (80293/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 65, 32, 79, 25, 74, 26], ⟨267, true, (115163/1000000)⟩⟩]
def state82 : List Endpoint := [⟨267, true, (115163/1000000)⟩, ⟨678, true, (80293/500000)⟩, ⟨567, true, (661/6250)⟩, ⟨345, false, (279193/1000000)⟩, ⟨145, false, (245421/500000)⟩, ⟨13, true, (405231/1000000)⟩, ⟨468, true, (47641/250000)⟩, ⟨248, true, (185833/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 65, 19, 80, 15, 11, 39], ⟨247, true, (382981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [47, 2, 79, 44, 85, 37, 78], ⟨236, true, (126419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [57, 69, 32, 1, 57], ⟨279, false, (12483/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [57, 67, 27, 30, 33, 34, 66], ⟨679, true, (13243/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [57, 70, 44, 38, 9, 16], ⟨17, true, (219437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [58, 71, 45, 39, 8, 53], ⟨347, false, (451603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [10, 72, 74, 75, 20, 88, 11], ⟨37, true, (450301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 70, 74, 39, 29, 52, 78], ⟨367, true, (677/6250)⟩⟩]
def state83 : List Endpoint := [⟨367, true, (677/6250)⟩, ⟨37, true, (450301/1000000)⟩, ⟨347, false, (451603/1000000)⟩, ⟨17, true, (219437/1000000)⟩, ⟨679, true, (13243/125000)⟩, ⟨279, false, (12483/31250)⟩, ⟨236, true, (126419/1000000)⟩, ⟨247, true, (382981/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨367, true, (677/6250)⟩, ⟨37, true, (450301/1000000)⟩, ⟨347, false, (451603/1000000)⟩, ⟨17, true, (219437/1000000)⟩, ⟨679, true, (13243/125000)⟩, ⟨279, false, (12483/31250)⟩, ⟨236, true, (126419/1000000)⟩, ⟨247, true, (382981/1000000)⟩, ⟨267, true, (115163/1000000)⟩, ⟨678, true, (80293/500000)⟩, ⟨567, true, (661/6250)⟩, ⟨345, false, (279193/1000000)⟩, ⟨13, true, (405231/1000000)⟩, ⟨468, true, (47641/250000)⟩, ⟨248, true, (185833/1000000)⟩, ⟨489, true, (46297/125000)⟩, ⟨139, true, (359303/1000000)⟩, ⟨49, true, (256627/500000)⟩, ⟨123, true, (280111/1000000)⟩, ⟨379, true, (5489/40000)⟩, ⟨578, true, (155737/1000000)⟩, ⟨269, true, (182001/1000000)⟩, ⟨268, true, (68171/500000)⟩, ⟨26, true, (128729/1000000)⟩, ⟨135, true, (720807/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨469, false, (993302114701/2000000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 24, 26, 28, 31, 32, 34, 46, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [29, 38, 40, 20, 24, 25, 16], ⟨137, true, (373589/1000000)⟩⟩, ⟨.polynomial 43, [9, 5], ⟨249, true, (727957/1000000)⟩⟩, ⟨.polynomial 44, [2, 12], ⟨135, true, (72093/100000)⟩⟩, ⟨.polynomial 46, [58, 55, 16], ⟨48, true, (94141/250000)⟩⟩, ⟨.polynomial 47, [58, 7, 45], ⟨15, true, (405437/1000000)⟩⟩, ⟨.polynomial 86, [13, 27, 14], ⟨278, true, (412091/1000000)⟩⟩, ⟨.polynomial 54, [16, 46, 10], ⟨569, true, (4761/15625)⟩⟩, ⟨.polynomial 88, [19, 7, 8, 53, 34], ⟨36, true, (78377/500000)⟩⟩]
def state84 : List Endpoint := [⟨36, true, (78377/500000)⟩, ⟨569, true, (4761/15625)⟩, ⟨278, true, (412091/1000000)⟩, ⟨15, true, (405437/1000000)⟩, ⟨48, true, (94141/250000)⟩, ⟨135, true, (72093/100000)⟩, ⟨249, true, (727957/1000000)⟩, ⟨137, true, (373589/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 5, [56, 33, 55, 5, 36], ⟨358, true, (151069/1000000)⟩⟩, ⟨.polynomial 105, [20, 39, 0, 53, 6], ⟨458, false, (127311/500000)⟩⟩, ⟨.polynomial 56, [22, 51, 5, 9, 43], ⟨17, true, (109833/500000)⟩⟩, ⟨.polynomial 90, [18, 49, 5, 53, 16], ⟨478, true, (37021/200000)⟩⟩, ⟨.polynomial 80, [11, 54, 31, 55, 14], ⟨179, true, (105193/1000000)⟩⟩, ⟨.polynomial 58, [11, 17, 34, 55, 45], ⟨279, true, (37873/200000)⟩⟩, ⟨.polynomial 60, [11, 37, 9, 20, 26, 63, 50], ⟨126, true, (26383/125000)⟩⟩, ⟨.polynomial 92, [65, 40, 28, 33, 29, 61, 43], ⟨268, true, (136889/1000000)⟩⟩]
def state85 : List Endpoint := [⟨268, true, (136889/1000000)⟩, ⟨126, true, (26383/125000)⟩, ⟨279, true, (37873/200000)⟩, ⟨179, true, (105193/1000000)⟩, ⟨478, true, (37021/200000)⟩, ⟨17, true, (109833/500000)⟩, ⟨458, false, (127311/500000)⟩, ⟨358, true, (151069/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨268, true, (136889/1000000)⟩, ⟨126, true, (26383/125000)⟩, ⟨279, true, (37873/200000)⟩, ⟨179, true, (105193/1000000)⟩, ⟨478, true, (37021/200000)⟩, ⟨17, true, (109833/500000)⟩, ⟨458, false, (127311/500000)⟩, ⟨36, true, (78377/500000)⟩, ⟨569, true, (4761/15625)⟩, ⟨48, true, (94141/250000)⟩, ⟨135, true, (72093/100000)⟩, ⟨249, true, (727957/1000000)⟩, ⟨489, true, (46297/125000)⟩, ⟨49, true, (256627/500000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 31, 33, 42, 44, 47, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 63, 65, 67, 69, 70, 71, 72, 73] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 98, [9, 26, 12, 7, 13, 14, 18], ⟨346, true, (174351/1000000)⟩⟩, ⟨.polynomial 28, [32, 6, 23], ⟨15, true, (202833/500000)⟩⟩, ⟨.polynomial 84, [26, 25, 5], ⟨149, true, (291193/1000000)⟩⟩, ⟨.polynomial 33, [7, 26, 23], ⟨489, true, (74221/200000)⟩⟩, ⟨.polynomial 39, [2], ⟨13, true, (202833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [24, 4, 37, 12, 3, 15, 30], ⟨156, true, (91061/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [23, 27, 6, 7, 17, 3, 2], ⟨469, true, (361591/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [24, 28, 7, 8, 9, 10, 27], ⟨679, true, (106019/1000000)⟩⟩]
def state86 : List Endpoint := [⟨679, true, (106019/1000000)⟩, ⟨469, true, (361591/1000000)⟩, ⟨156, true, (91061/250000)⟩, ⟨13, true, (202833/500000)⟩, ⟨489, true, (74221/200000)⟩, ⟨149, true, (291193/1000000)⟩, ⟨15, true, (202833/500000)⟩, ⟨346, true, (174351/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [24, 28, 31, 12, 7, 22, 34], ⟨367, true, (21681/200000)⟩⟩]
def state87 : List Endpoint := [⟨367, true, (21681/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-202833/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-94141/250000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-727957/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-72093/100000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-74221/200000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-291193/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-4761/15625),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-21681/200000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-106019/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-361591/1000000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[10]), ((-419189/500000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-91061/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (202833/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((202833/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (94141/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((94141/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (727957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((727957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨135, true, (72093/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((72093/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (74221/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((74221/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (291193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((291193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (4761/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((4761/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (21681/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((21681/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (106019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((106019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (361591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((361591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (127311/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((127311/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨156, true, (91061/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((91061/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((127777/1000000),(5587/15625)), ((134783/1000000),(582613/2000000)), ((156887/250000),(215069/250000)), ((136471/250000),(198343/250000)), ((156887/250000),(215069/250000)), ((599061/1000000),(817773/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(516779/1000000)), ((360117/1000000),(300371/500000)), ((648049/1000000),(211159/250000)), ((419189/500000),1), ((127777/1000000),(20209/50000)), ((134783/1000000),(373307/1000000)), ((107873/125000),1)]

def box0 : Box := [((63131/500000),(200881/500000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((251413/500000),(795129/1000000)), ((313229/500000),(861093/1000000)), ((597367/1000000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((749529/2000000),(530267/1000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((400751/500000),1), ((63131/500000),(419209/1000000)), ((124563/1000000),(208933/500000)), ((42073/50000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(200881/500000)⟩, ⟨0,5,true,(597367/1000000)⟩, ⟨1,3,true,(251413/500000)⟩, ⟨1,11,false,(419209/1000000)⟩, ⟨2,12,false,(208933/500000)⟩, ⟨3,10,true,(400751/500000)⟩, ⟨4,3,false,(795129/1000000)⟩, ⟨5,4,true,(313229/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63131/500000),(200881/500000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((251413/500000),(4967/6250)), ((313229/500000),(861093/1000000)), ((597367/1000000),(107083/125000)), ((11651/31250),(623881/1000000)), ((749529/2000000),(530267/1000000)), ((346537/1000000),(611997/1000000)), ((623801/1000000),(425267/500000)), ((400751/500000),1), ((63131/500000),(208837/500000)), ((124563/1000000),(373751/1000000)), ((424527/500000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(208837/500000)⟩, ⟨7,3,false,(4967/6250)⟩, ⟨8,5,false,(107083/125000)⟩, ⟨8,13,true,(424527/500000)⟩, ⟨9,12,false,(373751/1000000)⟩, ⟨10,9,false,(425267/500000)⟩, ⟨11,6,false,(623881/1000000)⟩, ⟨12,8,true,(346537/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63131/500000),(200881/500000)), ((124563/1000000),(582613/2000000)), ((313229/500000),(861093/1000000)), ((101511/200000),(4967/6250)), ((313229/500000),(861093/1000000)), ((597367/1000000),(107083/125000)), ((81131/200000),(117091/200000)), ((749529/2000000),(521047/1000000)), ((346537/1000000),(607351/1000000)), ((158127/250000),(425267/500000)), ((419189/500000),1), ((63131/500000),(208837/500000)), ((124563/1000000),(373751/1000000)), ((424527/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(158127/250000)⟩, ⟨14,8,false,(607351/1000000)⟩, ⟨15,3,true,(101511/200000)⟩, ⟨16,6,true,(81131/200000)⟩, ⟨17,6,false,(117091/200000)⟩, ⟨18,7,false,(521047/1000000)⟩, ⟨19,2,true,(313229/500000)⟩, ⟨20,10,true,(419189/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126781/1000000),(385439/1000000)), ((127417/1000000),(582613/2000000)), ((313229/500000),(430437/500000)), ((101511/200000),(4967/6250)), ((313229/500000),(430437/500000)), ((299003/500000),(107083/125000)), ((81131/200000),(117091/200000)), ((749529/2000000),(521047/1000000)), ((346537/1000000),(607351/1000000)), ((158127/250000),(425267/500000)), ((419189/500000),1), ((63131/500000),(208837/500000)), ((127327/1000000),(373751/1000000)), ((424527/500000),1)]
def cutGroup3 : List Cut := [⟨21,2,false,(430437/500000)⟩, ⟨22,4,false,(430437/500000)⟩, ⟨23,12,true,(127327/1000000)⟩, ⟨24,1,true,(127327/1000000)⟩, ⟨25,0,true,(126781/1000000)⟩, ⟨26,1,true,(127417/1000000)⟩, ⟨0,0,false,(385439/1000000)⟩, ⟨0,5,true,(299003/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126781/1000000),(385439/1000000)), ((127417/1000000),(582613/2000000)), ((313229/500000),(860763/1000000)), ((101511/200000),(794191/1000000)), ((62693/100000),(430437/500000)), ((299003/500000),(207229/250000)), ((81131/200000),(117091/200000)), ((749529/2000000),(521047/1000000)), ((346537/1000000),(607351/1000000)), ((158127/250000),(425267/500000)), ((419189/500000),1), ((31699/250000),(203569/500000)), ((127417/1000000),(373751/1000000)), ((424527/500000),1)]
def cutGroup4 : List Cut := [⟨27,12,true,(127417/1000000)⟩, ⟨28,11,true,(31699/250000)⟩, ⟨3,2,false,(860763/1000000)⟩, ⟨4,3,false,(794339/1000000)⟩, ⟨5,4,true,(62693/100000)⟩, ⟨6,11,false,(203569/500000)⟩, ⟨7,3,false,(794191/1000000)⟩, ⟨8,5,false,(207229/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126781/1000000),(385439/1000000)), ((127417/1000000),(582613/2000000)), ((313229/500000),(860763/1000000)), ((65757/125000),(794191/1000000)), ((62693/100000),(430437/500000)), ((299003/500000),(207229/250000)), ((6369/15625),(117091/200000)), ((749529/2000000),(521047/1000000)), ((70651/200000),(602861/1000000)), ((63607/100000),(211579/250000)), ((419189/500000),1), ((31699/250000),(203569/500000)), ((127417/1000000),(93383/250000)), ((26731/31250),1)]
def cutGroup5 : List Cut := [⟨8,13,true,(26731/31250)⟩, ⟨9,12,false,(93383/250000)⟩, ⟨10,9,false,(211579/250000)⟩, ⟨12,8,true,(70651/200000)⟩, ⟨13,9,true,(63607/100000)⟩, ⟨14,8,false,(602861/1000000)⟩, ⟨15,3,true,(65757/125000)⟩, ⟨16,6,true,(6369/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25363/200000),(385439/1000000)), ((127417/1000000),(582613/2000000)), ((62693/100000),(860649/1000000)), ((65757/125000),(794191/1000000)), ((62693/100000),(860649/1000000)), ((299003/500000),(207229/250000)), ((6369/15625),(585167/1000000)), ((749529/2000000),(519521/1000000)), ((70651/200000),(602861/1000000)), ((63607/100000),(211579/250000)), ((419189/500000),1), ((25363/200000),(203569/500000)), ((127417/1000000),(93383/250000)), ((26731/31250),1)]
def cutGroup6 : List Cut := [⟨17,6,false,(585167/1000000)⟩, ⟨18,7,false,(519521/1000000)⟩, ⟨19,2,true,(62693/100000)⟩, ⟨19,4,false,(860763/1000000)⟩, ⟨29,0,true,(25363/200000)⟩, ⟨30,11,true,(25363/200000)⟩, ⟨21,2,false,(860649/1000000)⟩, ⟨22,4,false,(860649/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127713/1000000),(5587/15625)), ((132629/1000000),(582613/2000000)), ((62693/100000),(860649/1000000)), ((65757/125000),(794191/1000000)), ((62693/100000),(860649/1000000)), ((599061/1000000),(207229/250000)), ((6369/15625),(585167/1000000)), ((749529/2000000),(519521/1000000)), ((70651/200000),(602861/1000000)), ((63607/100000),(211579/250000)), ((419189/500000),1), ((127743/1000000),(203569/500000)), ((132629/1000000),(93383/250000)), ((26731/31250),1)]
def cutGroup7 : List Cut := [⟨23,12,true,(132459/1000000)⟩, ⟨24,1,true,(132459/1000000)⟩, ⟨25,0,true,(127713/1000000)⟩, ⟨26,1,true,(132629/1000000)⟩, ⟨0,0,false,(5587/15625)⟩, ⟨0,5,true,(599061/1000000)⟩, ⟨27,12,true,(132629/1000000)⟩, ⟨28,11,true,(127743/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127713/1000000),(5587/15625)), ((132629/1000000),(582613/2000000)), ((62693/100000),(172091/200000)), ((65757/125000),(198343/250000)), ((156887/250000),(860649/1000000)), ((599061/1000000),(817773/1000000)), ((6369/15625),(585167/1000000)), ((749529/2000000),(519521/1000000)), ((70651/200000),(602861/1000000)), ((63607/100000),(211579/250000)), ((419189/500000),1), ((127743/1000000),(20209/50000)), ((132629/1000000),(373307/1000000)), ((107873/125000),1)]
def cutGroup8 : List Cut := [⟨3,2,false,(172091/200000)⟩, ⟨4,3,false,(793563/1000000)⟩, ⟨5,4,true,(156887/250000)⟩, ⟨6,11,false,(20209/50000)⟩, ⟨7,3,false,(198343/250000)⟩, ⟨8,5,false,(817773/1000000)⟩, ⟨8,13,true,(107873/125000)⟩, ⟨9,12,false,(373307/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127713/1000000),(5587/15625)), ((132629/1000000),(582613/2000000)), ((62693/100000),(172091/200000)), ((136471/250000),(198343/250000)), ((156887/250000),(860649/1000000)), ((599061/1000000),(817773/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(129613/250000)), ((360117/1000000),(300371/500000)), ((648049/1000000),(211159/250000)), ((419189/500000),1), ((127743/1000000),(20209/50000)), ((132629/1000000),(373307/1000000)), ((107873/125000),1)]
def cutGroup9 : List Cut := [⟨31,7,false,(129613/250000)⟩, ⟨10,9,false,(211159/250000)⟩, ⟨12,8,true,(360117/1000000)⟩, ⟨13,9,true,(648049/1000000)⟩, ⟨14,8,false,(300371/500000)⟩, ⟨15,3,true,(136471/250000)⟩, ⟨16,6,true,(411107/1000000)⟩, ⟨17,6,false,(58489/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127777/1000000),(5587/15625)), ((132629/1000000),(582613/2000000)), ((156887/250000),(215069/250000)), ((136471/250000),(198343/250000)), ((156887/250000),(215069/250000)), ((599061/1000000),(817773/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(516779/1000000)), ((360117/1000000),(300371/500000)), ((648049/1000000),(211159/250000)), ((419189/500000),1), ((127777/1000000),(20209/50000)), ((134783/1000000),(373307/1000000)), ((107873/125000),1)]
def cutGroup10 : List Cut := [⟨18,7,false,(516779/1000000)⟩, ⟨19,2,true,(156887/250000)⟩, ⟨19,4,false,(172091/200000)⟩, ⟨29,0,true,(127777/1000000)⟩, ⟨30,11,true,(127777/1000000)⟩, ⟨21,2,false,(215069/250000)⟩, ⟨22,4,false,(215069/250000)⟩, ⟨23,12,true,(134783/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,1,true,(134783/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-78895168479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-77764271511/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-3584404179/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-29669094947/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-107765546857/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1423971747/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-38204837577/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-723756568599/4000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-222334799741/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-32703272447/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-458922996227/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-29974256153/200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12729397299/100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-152271697/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((20782129619/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((43666855087/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨569, false, (907207957203/2000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨156, false, (60961541297/125000000000)⟩, ⟨489, false, (609279739731/1000000000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨148, false, (334769369211/500000000000)⟩, ⟨456, false, (165579766801/500000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨359, false, (725493/1000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨134, false, (200615050313/250000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨235, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨14, false, (172499/250000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨25, false, (7730496659/15625000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (41232456777/100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (58055864133/250000000000)⟩, ⟨346, true, (81434053613/500000000000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨289, true, (219485494633/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (14539446559/125000000000)⟩, ⟨126, true, (723756568599/4000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (85995858733/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (504045510507/4000000000000)⟩, ⟨234, true, (91774427493/500000000000)⟩, ⟨89, true, (101582267341/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (246734853533/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16720017381/62500000000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (39549406681/200000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (636473330471/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((636473330471/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (651936104523/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((651936104523/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (907207957203/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((907207957203/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (50398332149/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50398332149/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (60961541297/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((60961541297/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (609279739731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((609279739731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (967736216263/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((967736216263/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (420790346339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((420790346339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (334769369211/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((334769369211/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (165579766801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((165579766801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (111671474213/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((111671474213/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (568551863891/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((568551863891/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (725493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((725493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (215069/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((215069/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (38169897679/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((38169897679/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (200615050313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((200615050313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (865217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((865217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (762027694681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((762027694681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (998191908151/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((998191908151/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1513188789847/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1513188789847/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (865217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((865217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (814484160017/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((814484160017/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (725493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((725493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (725493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((725493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (872223/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((872223/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (632791680939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((632791680939/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (872223/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((872223/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (182480211649/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((182480211649/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (37099187431/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((37099187431/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (815869284219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((815869284219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (172499/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((172499/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (798052562087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((798052562087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (215069/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((215069/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (45779982619/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((45779982619/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (100500159887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((100500159887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (7730496659/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((7730496659/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (242260268963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((242260268963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (41232456777/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-41232456777/100000000000))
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
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (58055864133/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-58055864133/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (81434053613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-81434053613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (138328525787/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-138328525787/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (34931/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-34931/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (219485494633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-219485494633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (14539446559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-14539446559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (723756568599/4000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-723756568599/4000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85995858733/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85995858733/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1167140388499/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1167140388499/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (504045510507/4000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-504045510507/4000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (91774427493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-91774427493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (101582267341/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-101582267341/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (246734853533/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-246734853533/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (16720017381/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-16720017381/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (78895168479/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-78895168479/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (156887/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-156887/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (39549406681/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-39549406681/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,1,8⟩
def clause : Clause := [[(1,[249, 189]), (-1,[129, 489]), (-1,[289, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 4 5 1 7
def clause : Clause := [[(1,[145, 27]), (-1,[157, 24]), (-1,[147, 25]), (-1,[457, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (-1,[678, 459]), (1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,2,5,9⟩
def clause : Clause := [[(-1,[26, 569]), (1,[56, 269]), (-1,[69, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C82.terms (by
      have h := p.upper_area.2
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 89, 65], ⟨34, true, (206829/500000)⟩⟩, ⟨.polynomial 1, [92, 85, 59], ⟨37, true, (34379/100000)⟩⟩, ⟨.polynomial 2, [66, 58, 51], ⟨349, true, (418223/1000000)⟩⟩, ⟨.polynomial 3, [100, 91, 97, 95, 38], ⟨13, true, (85203/500000)⟩⟩, ⟨.polynomial 4, [100, 75, 98, 80, 25], ⟨29, true, (59543/500000)⟩⟩, ⟨.polynomial 5, [72, 65, 68, 67, 20], ⟨358, true, (129009/1000000)⟩⟩, ⟨.polynomial 6, [69, 65, 3, 66, 21], ⟨389, true, (88871/500000)⟩⟩, ⟨.polynomial 7, [85, 56, 83, 58, 14], ⟨247, true, (282359/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (282359/1000000)⟩, ⟨389, true, (88871/500000)⟩, ⟨358, true, (129009/1000000)⟩, ⟨29, true, (59543/500000)⟩, ⟨13, true, (85203/500000)⟩, ⟨349, true, (418223/1000000)⟩, ⟨37, true, (34379/100000)⟩, ⟨34, true, (206829/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 54, 95, 70, 36], ⟨357, true, (51763/250000)⟩⟩, ⟨.polynomial 9, [96, 54, 95, 55, 37], ⟨578, true, (70957/500000)⟩⟩, ⟨.polynomial 10, [71, 52, 67, 57, 10], ⟨356, true, (163067/1000000)⟩⟩, ⟨.polynomial 11, [6, 61, 96, 87, 40], ⟨129, true, (119831/1000000)⟩⟩, ⟨.polynomial 12, [0, 60, 80, 62, 32], ⟨189, true, (5631/31250)⟩⟩, ⟨.polynomial 13, [89, 50, 81, 62, 18], ⟨279, true, (34587/200000)⟩⟩, ⟨.polynomial 14, [60, 110, 65, 109, 68, 108, 24], ⟨27, true, (118621/1000000)⟩⟩, ⟨.polynomial 15, [52, 105, 63, 102, 64, 101, 40], ⟨478, true, (30569/200000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (30569/200000)⟩, ⟨27, true, (118621/1000000)⟩, ⟨279, true, (34587/200000)⟩, ⟨189, true, (5631/31250)⟩, ⟨129, true, (119831/1000000)⟩, ⟨356, true, (163067/1000000)⟩, ⟨578, true, (70957/500000)⟩, ⟨357, true, (51763/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 89, 73, 91, 75, 90, 39], ⟨169, true, (126647/1000000)⟩⟩, ⟨.polynomial 17, [68, 10, 56, 80, 66, 77, 24], ⟨378, true, (121499/1000000)⟩⟩, ⟨.polynomial 18, [95, 74, 88, 15, 10, 75, 40], ⟨467, true, (3179/31250)⟩⟩, ⟨.polynomial 19, [1, 63, 56, 81, 12, 65, 22], ⟨379, true, (114551/1000000)⟩⟩, ⟨.polynomial 20, [98, 58, 70, 90, 8, 1, 40], ⟨167, true, (26701/250000)⟩⟩, ⟨.polynomial 21, [88, 0, 76, 79, 87, 64, 34], ⟨467, true, (26831/250000)⟩⟩, ⟨.polynomial 22, [114, 61, 110, 2, 18, 63, 35], ⟨79, true, (123413/1000000)⟩⟩, ⟨.polynomial 23, [89, 60, 83, 72, 86, 62, 31], ⟨379, true, (128527/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (128527/1000000)⟩, ⟨79, true, (123413/1000000)⟩, ⟨467, true, (26831/250000)⟩, ⟨167, true, (26701/250000)⟩, ⟨379, true, (114551/1000000)⟩, ⟨467, true, (3179/31250)⟩, ⟨378, true, (121499/1000000)⟩, ⟨169, true, (126647/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [112, 61, 70, 106, 111, 11, 25], ⟨17, true, (30867/250000)⟩⟩, ⟨.polynomial 25, [112, 0, 71], ⟨15, true, (77367/250000)⟩⟩, ⟨.polynomial 26, [113, 3, 67], ⟨59, true, (309413/1000000)⟩⟩, ⟨.polynomial 27, [18, 3, 68], ⟨359, true, (428579/1000000)⟩⟩, ⟨.polynomial 28, [89, 86, 7], ⟨137, true, (73201/250000)⟩⟩, ⟨.polynomial 29, [90, 86, 12], ⟨139, true, (312647/1000000)⟩⟩, ⟨.polynomial 30, [8, 79, 68], ⟨469, true, (73331/250000)⟩⟩, ⟨.polynomial 31, [15, 80, 68], ⟨489, true, (67769/200000)⟩⟩]
def state3 : List Endpoint := [⟨489, true, (67769/200000)⟩, ⟨469, true, (73331/250000)⟩, ⟨139, true, (312647/1000000)⟩, ⟨137, true, (73201/250000)⟩, ⟨359, true, (428579/1000000)⟩, ⟨59, true, (309413/1000000)⟩, ⟨15, true, (77367/250000)⟩, ⟨17, true, (30867/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨489, true, (67769/200000)⟩, ⟨469, true, (73331/250000)⟩, ⟨139, true, (312647/1000000)⟩, ⟨137, true, (73201/250000)⟩, ⟨359, true, (428579/1000000)⟩, ⟨59, true, (309413/1000000)⟩, ⟨15, true, (77367/250000)⟩, ⟨17, true, (30867/250000)⟩, ⟨379, true, (128527/1000000)⟩, ⟨27, true, (118621/1000000)⟩, ⟨279, true, (34587/200000)⟩, ⟨129, true, (119831/1000000)⟩, ⟨356, true, (163067/1000000)⟩, ⟨578, true, (70957/500000)⟩, ⟨357, true, (51763/250000)⟩, ⟨358, true, (129009/1000000)⟩, ⟨37, true, (34379/100000)⟩, ⟨34, true, (206829/500000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨569, false, (907207957203/2000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨156, false, (60961541297/125000000000)⟩, ⟨489, false, (609279739731/1000000000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨456, false, (165579766801/500000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨359, false, (725493/1000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨235, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨14, false, (172499/250000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (81434053613/500000000000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (723756568599/4000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (504045510507/4000000000000)⟩, ⟨234, true, (91774427493/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (246734853533/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16720017381/62500000000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 20, 21, 22, 23, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 76, 78, 81, 82, 83, 84, 85, 86, 87, 89, 92, 93, 94, 95, 97, 98, 99, 101, 104, 106, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 55, 52], ⟨589, true, (163957/500000)⟩⟩, ⟨.polynomial 33, [7, 23], ⟨16, true, (10121/62500)⟩⟩, ⟨.polynomial 34, [7, 22], ⟨69, true, (172217/1000000)⟩⟩, ⟨.polynomial 35, [4, 28], ⟨146, true, (172671/1000000)⟩⟩, ⟨.polynomial 36, [4, 28], ⟨468, true, (89287/500000)⟩⟩, ⟨.polynomial 37, [69, 27], ⟨456, true, (145993/1000000)⟩⟩, ⟨.polynomial 38, [12], ⟨13, true, (77367/250000)⟩⟩, ⟨.polynomial 39, [71], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (77367/250000)⟩, ⟨456, true, (145993/1000000)⟩, ⟨468, true, (89287/500000)⟩, ⟨146, true, (172671/1000000)⟩, ⟨69, true, (172217/1000000)⟩, ⟨16, true, (10121/62500)⟩, ⟨589, true, (163957/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 78, 94, 96, 14, 76, 72], ⟨156, true, (67693/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 79, 95, 97, 94, 23, 72], ⟨567, true, (2687/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [59, 80, 96, 98, 17, 13, 70], ⟨167, true, (62571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [60, 81, 97, 99, 94, 13, 70], ⟨169, true, (32191/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [59, 77, 9, 100, 96, 27, 11], ⟨568, true, (26351/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 70, 20, 98, 103, 88, 87], ⟨267, true, (106777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [58, 71, 21, 99, 31, 86, 85], ⟨347, true, (247441/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [54, 27, 90, 95, 24, 31, 100], ⟨67, true, (130907/1000000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (130907/1000000)⟩, ⟨347, true, (247441/1000000)⟩, ⟨267, true, (106777/1000000)⟩, ⟨568, true, (26351/125000)⟩, ⟨169, true, (32191/200000)⟩, ⟨167, true, (62571/500000)⟩, ⟨567, true, (2687/25000)⟩, ⟨156, true, (67693/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 12, 90, 93, 95, 85, 82], ⟨368, true, (114237/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [50, 71, 90, 91, 93, 76, 17], ⟨469, true, (343857/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [51, 72, 91, 92, 28, 71, 70], ⟨679, true, (20551/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 15, 86, 89, 112, 111, 110], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 75, 28, 34, 13, 26, 103], ⟨17, true, (159097/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [49, 9, 86, 88, 89, 25], ⟨356, true, (22953/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [49, 79, 82, 85, 17, 9, 76], ⟨678, true, (8459/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [45, 12, 13, 80, 38, 89, 6], ⟨378, true, (77169/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (77169/500000)⟩, ⟨678, true, (8459/62500)⟩, ⟨356, true, (22953/125000)⟩, ⟨17, true, (159097/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (20551/200000)⟩, ⟨469, true, (343857/1000000)⟩, ⟨368, true, (114237/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [44, 5, 79, 14, 86, 19, 24], ⟨478, true, (42199/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 77, 80, 38, 93, 91, 27], ⟨137, true, (86381/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 78, 81, 39, 4, 9, 91], ⟨367, true, (108957/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [46, 79, 82, 40, 18, 81, 15], ⟨167, true, (17851/125000)⟩⟩, ⟨.polynomial 40, [104, 79], ⟨49, true, (86687/200000)⟩⟩, ⟨.polynomial 41, [15, 10], ⟨249, true, (358191/500000)⟩⟩, ⟨.polynomial 42, [3, 20], ⟨135, true, (723287/1000000)⟩⟩, ⟨.polynomial 43, [11, 117, 108], ⟨24, true, (302991/1000000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (302991/1000000)⟩, ⟨135, true, (723287/1000000)⟩, ⟨249, true, (358191/500000)⟩, ⟨49, true, (86687/200000)⟩, ⟨167, true, (17851/125000)⟩, ⟨367, true, (108957/1000000)⟩, ⟨137, true, (86381/250000)⟩, ⟨478, true, (42199/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (302991/1000000)⟩, ⟨135, true, (723287/1000000)⟩, ⟨249, true, (358191/500000)⟩, ⟨49, true, (86687/200000)⟩, ⟨167, true, (17851/125000)⟩, ⟨367, true, (108957/1000000)⟩, ⟨137, true, (86381/250000)⟩, ⟨478, true, (42199/250000)⟩, ⟨378, true, (77169/500000)⟩, ⟨678, true, (8459/62500)⟩, ⟨356, true, (22953/125000)⟩, ⟨17, true, (159097/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (20551/200000)⟩, ⟨469, true, (343857/1000000)⟩, ⟨368, true, (114237/1000000)⟩, ⟨67, true, (130907/1000000)⟩, ⟨347, true, (247441/1000000)⟩, ⟨568, true, (26351/125000)⟩, ⟨169, true, (32191/200000)⟩, ⟨567, true, (2687/25000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (77367/250000)⟩, ⟨456, true, (145993/1000000)⟩, ⟨468, true, (89287/500000)⟩, ⟨16, true, (10121/62500)⟩, ⟨359, true, (428579/1000000)⟩, ⟨379, true, (128527/1000000)⟩, ⟨129, true, (119831/1000000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨569, false, (907207957203/2000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨156, false, (60961541297/125000000000)⟩, ⟨489, false, (609279739731/1000000000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨456, false, (165579766801/500000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨14, false, (172499/250000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (504045510507/4000000000000)⟩, ⟨234, true, (91774427493/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16720017381/62500000000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 27, 30, 36, 40, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 103, 104, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 125] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [90, 16, 5], ⟨37, true, (198827/500000)⟩⟩, ⟨.polynomial 44, [89, 86, 25], ⟨48, true, (182287/500000)⟩⟩, ⟨.polynomial 45, [89, 13, 68], ⟨15, true, (345097/1000000)⟩⟩, ⟨.polynomial 46, [28, 88, 66], ⟨18, true, (10873/31250)⟩⟩, ⟨.polynomial 47, [87, 83, 14], ⟨235, true, (80527/200000)⟩⟩, ⟨.polynomial 48, [85, 84, 28], ⟨245, true, (331993/1000000)⟩⟩, ⟨.polynomial 2, [23, 33, 73], ⟨349, true, (58621/125000)⟩⟩, ⟨.polynomial 49, [82, 22, 70], ⟨138, true, (300237/1000000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (300237/1000000)⟩, ⟨349, true, (58621/125000)⟩, ⟨245, true, (331993/1000000)⟩, ⟨235, true, (80527/200000)⟩, ⟨18, true, (10873/31250)⟩, ⟨15, true, (345097/1000000)⟩, ⟨48, true, (182287/500000)⟩, ⟨37, true, (198827/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [83, 82, 27], ⟨139, true, (69391/200000)⟩⟩, ⟨.polynomial 51, [16, 76, 70], ⟨489, true, (88699/250000)⟩⟩, ⟨.polynomial 52, [76, 30, 14], ⟨156, true, (42911/125000)⟩⟩, ⟨.polynomial 53, [31, 75, 24], ⟨569, true, (60647/200000)⟩⟩, ⟨.polynomial 4, [12, 40, 104, 14, 59], ⟨29, true, (1011/8000)⟩⟩, ⟨.polynomial 54, [106, 14, 35, 8, 70], ⟨123, true, (223031/1000000)⟩⟩, ⟨.polynomial 5, [92, 6, 90, 15, 35], ⟨358, true, (75739/500000)⟩⟩, ⟨.polynomial 55, [92, 89, 8, 90, 54], ⟨346, true, (83609/500000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (83609/500000)⟩, ⟨358, true, (75739/500000)⟩, ⟨123, true, (223031/1000000)⟩, ⟨29, true, (1011/8000)⟩, ⟨569, true, (60647/200000)⟩, ⟨156, true, (42911/125000)⟩, ⟨489, true, (88699/250000)⟩, ⟨139, true, (69391/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [92, 7, 9, 8, 37], ⟨389, true, (240039/1000000)⟩⟩, ⟨.polynomial 56, [101, 7, 19, 93, 58], ⟨248, true, (86289/500000)⟩⟩, ⟨.polynomial 57, [99, 8, 0, 86, 64], ⟨148, true, (36869/125000)⟩⟩, ⟨.polynomial 8, [110, 85, 106, 20, 72], ⟨357, true, (211641/1000000)⟩⟩, ⟨.polynomial 58, [42, 86, 17, 26, 60], ⟨17, true, (8603/50000)⟩⟩, ⟨.polynomial 59, [101, 9, 100, 35, 58], ⟨269, true, (181723/1000000)⟩⟩, ⟨.polynomial 10, [97, 10, 96, 11, 51], ⟨356, true, (23617/125000)⟩⟩, ⟨.polynomial 11, [10, 91, 109, 25, 77], ⟨129, true, (999/8000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (999/8000)⟩, ⟨356, true, (23617/125000)⟩, ⟨269, true, (181723/1000000)⟩, ⟨17, true, (8603/50000)⟩, ⟨357, true, (211641/1000000)⟩, ⟨148, true, (36869/125000)⟩, ⟨248, true, (86289/500000)⟩, ⟨389, true, (240039/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [26, 37, 2, 91, 59], ⟨279, true, (187059/1000000)⟩⟩, ⟨.polynomial 61, [103, 4, 98, 24, 102, 112, 65], ⟨47, true, (108363/500000)⟩⟩, ⟨.polynomial 62, [27, 38, 23, 109, 48, 105, 83], ⟨126, true, (36473/200000)⟩⟩, ⟨.polynomial 63, [116, 102, 50, 49, 115, 28, 48], ⟨56, true, (2976/15625)⟩⟩, ⟨.polynomial 64, [116, 19, 42, 50, 31, 103, 49], ⟨69, true, (248251/1000000)⟩⟩, ⟨.polynomial 65, [109, 21, 53, 15, 11, 104, 50], ⟨268, true, (58113/500000)⟩⟩, ⟨.polynomial 66, [24, 104, 109, 23, 110, 56, 78], ⟨456, true, (157613/1000000)⟩⟩, ⟨.polynomial 67, [51, 21, 40, 101, 49, 98, 66], ⟨578, true, (7267/50000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (7267/50000)⟩, ⟨456, true, (157613/1000000)⟩, ⟨268, true, (58113/500000)⟩, ⟨69, true, (248251/1000000)⟩, ⟨56, true, (2976/15625)⟩, ⟨126, true, (36473/200000)⟩, ⟨47, true, (108363/500000)⟩, ⟨279, true, (187059/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [40, 97, 93, 33, 15, 98, 64], ⟨379, true, (128901/1000000)⟩⟩, ⟨.polynomial 68, [33, 99, 114, 120, 125, 105, 88], ⟨257, true, (33007/250000)⟩⟩, ⟨.polynomial 69, [110, 96, 24, 40, 17, 103, 75], ⟨178, true, (201157/1000000)⟩⟩, ⟨.polynomial 70, [113, 98, 108, 50, 36, 59, 56], ⟨568, true, (30171/125000)⟩⟩, ⟨.polynomial 71, [17, 110, 28, 50, 112, 55, 57], ⟨689, true, (100997/500000)⟩⟩, ⟨.polynomial 22, [128, 99, 34, 4, 59, 101, 77], ⟨79, true, (38251/250000)⟩⟩, ⟨.polynomial 72, [39, 99, 30, 102, 23, 100, 70], ⟨379, true, (67757/500000)⟩⟩, ⟨.polynomial 73, [129, 127, 23], ⟨34, true, (52251/125000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (52251/125000)⟩, ⟨379, true, (67757/500000)⟩, ⟨79, true, (38251/250000)⟩, ⟨689, true, (100997/500000)⟩, ⟨568, true, (30171/125000)⟩, ⟨178, true, (201157/1000000)⟩, ⟨257, true, (33007/250000)⟩, ⟨379, true, (128901/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (52251/125000)⟩, ⟨379, true, (67757/500000)⟩, ⟨79, true, (38251/250000)⟩, ⟨689, true, (100997/500000)⟩, ⟨568, true, (30171/125000)⟩, ⟨178, true, (201157/1000000)⟩, ⟨257, true, (33007/250000)⟩, ⟨578, true, (7267/50000)⟩, ⟨456, true, (157613/1000000)⟩, ⟨268, true, (58113/500000)⟩, ⟨69, true, (248251/1000000)⟩, ⟨56, true, (2976/15625)⟩, ⟨126, true, (36473/200000)⟩, ⟨47, true, (108363/500000)⟩, ⟨279, true, (187059/1000000)⟩, ⟨129, true, (999/8000)⟩, ⟨356, true, (23617/125000)⟩, ⟨17, true, (8603/50000)⟩, ⟨357, true, (211641/1000000)⟩, ⟨389, true, (240039/1000000)⟩, ⟨346, true, (83609/500000)⟩, ⟨489, true, (88699/250000)⟩, ⟨139, true, (69391/200000)⟩, ⟨138, true, (300237/1000000)⟩, ⟨18, true, (10873/31250)⟩, ⟨48, true, (182287/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (723287/1000000)⟩, ⟨249, true, (358191/500000)⟩, ⟨137, true, (86381/250000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (343857/1000000)⟩, ⟨347, true, (247441/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨569, false, (907207957203/2000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨156, false, (60961541297/125000000000)⟩, ⟨489, false, (609279739731/1000000000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨14, false, (172499/250000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (504045510507/4000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16720017381/62500000000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 30, 31, 32, 36, 38, 40, 41, 42, 46, 52, 54, 57, 61, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [13, 2, 70], ⟨49, true, (46273/100000)⟩⟩, ⟨.polynomial 25, [90, 18, 70], ⟨15, true, (17903/50000)⟩⟩, ⟨.polynomial 75, [13, 89, 6], ⟨58, true, (16401/31250)⟩⟩, ⟨.polynomial 76, [90, 13, 6], ⟨89, true, (108649/200000)⟩⟩, ⟨.polynomial 77, [90, 86, 20], ⟨235, true, (407947/1000000)⟩⟩, ⟨.polynomial 78, [88, 87, 13], ⟨245, true, (343613/1000000)⟩⟩, ⟨.polynomial 79, [38, 7, 76], ⟨349, true, (95191/200000)⟩⟩, ⟨.polynomial 27, [25, 8, 75], ⟨359, true, (88031/200000)⟩⟩]
def state13 : List Endpoint := [⟨359, true, (88031/200000)⟩, ⟨349, true, (95191/200000)⟩, ⟨245, true, (343613/1000000)⟩, ⟨235, true, (407947/1000000)⟩, ⟨89, true, (108649/200000)⟩, ⟨58, true, (16401/31250)⟩, ⟨15, true, (17903/50000)⟩, ⟨49, true, (46273/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 80, [77, 15, 13], ⟨158, true, (439497/1000000)⟩⟩, ⟨.polynomial 81, [34, 73], ⟨248, true, (191901/1000000)⟩⟩, ⟨.polynomial 33, [8, 48], ⟨16, true, (93681/500000)⟩⟩, ⟨.polynomial 35, [42, 52], ⟨146, true, (101209/500000)⟩⟩, ⟨.polynomial 36, [33, 52], ⟨468, true, (186981/1000000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (17903/50000)⟩⟩, ⟨.polynomial 82, [41], ⟨345, false, (276713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 35, 105, 107, 13, 42, 91], ⟨156, true, (353457/1000000)⟩⟩]
def state14 : List Endpoint := [⟨156, true, (353457/1000000)⟩, ⟨345, false, (276713/1000000)⟩, ⟨13, true, (17903/50000)⟩, ⟨468, true, (186981/1000000)⟩, ⟨146, true, (101209/500000)⟩, ⟨16, true, (93681/500000)⟩, ⟨248, true, (191901/1000000)⟩, ⟨158, true, (439497/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 36, 106, 108, 105, 34, 91], ⟨567, true, (108063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [79, 37, 107, 109, 105, 39, 88], ⟨169, true, (165311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 87, 35, 107, 48, 100, 30], ⟨267, true, (2769/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 88, 36, 108, 19, 100, 99], ⟨347, true, (248123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 89, 37, 109, 17, 11], ⟨578, true, (30217/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 25, 108, 32, 116, 16, 106], ⟨236, true, (6329/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 90, 24, 111, 48, 16, 50], ⟨247, true, (5837/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 11, 35, 106, 108, 102, 46], ⟨368, true, (58331/500000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (58331/500000)⟩, ⟨247, true, (5837/15625)⟩, ⟨236, true, (6329/50000)⟩, ⟨578, true, (30217/200000)⟩, ⟨347, true, (248123/1000000)⟩, ⟨267, true, (2769/25000)⟩, ⟨169, true, (165311/1000000)⟩, ⟨567, true, (108063/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 94, 38, 1, 14, 45], ⟨478, true, (86907/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [72, 92, 34, 37, 53, 96, 46], ⟨469, true, (175259/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [73, 93, 35, 38, 40, 92, 91], ⟨679, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 15, 105, 47, 122, 53, 121], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [72, 12, 106, 44, 13, 70], ⟨456, false, (164281/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [73, 98, 58, 47, 15, 27], ⟨17, true, (4563/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [74, 99, 59, 48, 15, 63], ⟨347, false, (116153/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [74, 13, 108, 109, 111, 24], ⟨346, true, (168361/1000000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (168361/1000000)⟩, ⟨347, false, (116153/250000)⟩, ⟨17, true, (4563/25000)⟩, ⟨456, false, (164281/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (104479/1000000)⟩, ⟨469, true, (175259/500000)⟩, ⟨478, true, (86907/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 14, 109, 110, 59, 24], ⟨356, true, (47577/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 102, 105, 108, 33, 126, 19], ⟨37, true, (53331/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 100, 104, 106, 59, 58, 30], ⟨78, true, (197389/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [76, 101, 105, 107, 114, 58, 54], ⟨378, true, (171299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [75, 101, 106, 11, 35, 32], ⟨79, true, (153551/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [73, 10, 105, 20, 111, 24, 58], ⟨478, true, (43659/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 103, 106, 17, 65, 61, 60], ⟨137, true, (92853/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 104, 107, 18, 6, 15, 116], ⟨367, true, (6891/62500)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (6891/62500)⟩, ⟨137, true, (92853/250000)⟩, ⟨478, true, (43659/250000)⟩, ⟨79, true, (153551/1000000)⟩, ⟨378, true, (171299/1000000)⟩, ⟨78, true, (197389/500000)⟩, ⟨37, true, (53331/125000)⟩, ⟨356, true, (47577/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨367, true, (6891/62500)⟩, ⟨137, true, (92853/250000)⟩, ⟨478, true, (43659/250000)⟩, ⟨79, true, (153551/1000000)⟩, ⟨378, true, (171299/1000000)⟩, ⟨78, true, (197389/500000)⟩, ⟨37, true, (53331/125000)⟩, ⟨356, true, (47577/250000)⟩, ⟨346, true, (168361/1000000)⟩, ⟨347, false, (116153/250000)⟩, ⟨17, true, (4563/25000)⟩, ⟨456, false, (164281/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (104479/1000000)⟩, ⟨469, true, (175259/500000)⟩, ⟨368, true, (58331/500000)⟩, ⟨247, true, (5837/15625)⟩, ⟨236, true, (6329/50000)⟩, ⟨347, true, (248123/1000000)⟩, ⟨267, true, (2769/25000)⟩, ⟨169, true, (165311/1000000)⟩, ⟨567, true, (108063/1000000)⟩, ⟨156, true, (353457/1000000)⟩, ⟨13, true, (17903/50000)⟩, ⟨468, true, (186981/1000000)⟩, ⟨16, true, (93681/500000)⟩, ⟨248, true, (191901/1000000)⟩, ⟨359, true, (88031/200000)⟩, ⟨245, true, (343613/1000000)⟩, ⟨379, true, (67757/500000)⟩, ⟨689, true, (100997/500000)⟩, ⟨257, true, (33007/250000)⟩, ⟨456, true, (157613/1000000)⟩, ⟨47, true, (108363/500000)⟩, ⟨129, true, (999/8000)⟩, ⟨134, false, (721/1000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨14, false, (172499/250000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16720017381/62500000000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 34, 41, 43, 46, 48, 53, 55, 73, 74, 75, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [19, 13], ⟨249, true, (722089/1000000)⟩⟩, ⟨.polynomial 42, [1, 22], ⟨135, true, (725169/1000000)⟩⟩, ⟨.polynomial 43, [14, 87, 81], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 0, [90, 88, 11], ⟨34, true, (419151/1000000)⟩⟩, ⟨.polynomial 44, [89, 86, 28], ⟨48, true, (372981/1000000)⟩⟩, ⟨.polynomial 83, [38, 8, 73], ⟨49, true, (463277/1000000)⟩⟩, ⟨.polynomial 45, [90, 16, 73], ⟨15, true, (9213/25000)⟩⟩, ⟨.polynomial 46, [32, 89, 72], ⟨18, true, (186681/500000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (186681/500000)⟩, ⟨15, true, (9213/25000)⟩, ⟨49, true, (463277/1000000)⟩, ⟨48, true, (372981/1000000)⟩, ⟨34, true, (419151/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (725169/1000000)⟩, ⟨249, true, (722089/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [25, 86, 15], ⟨235, true, (12809/31250)⟩⟩, ⟨.polynomial 2, [27, 38, 77], ⟨349, true, (476637/1000000)⟩⟩, ⟨.polynomial 49, [84, 25, 75], ⟨138, true, (151331/500000)⟩⟩, ⟨.polynomial 50, [85, 84, 31], ⟨139, true, (351311/1000000)⟩⟩, ⟨.polynomial 51, [14, 80, 76], ⟨489, true, (90159/250000)⟩⟩, ⟨.polynomial 53, [34, 79, 26], ⟨569, true, (152771/500000)⟩⟩, ⟨.polynomial 4, [11, 48, 103, 13, 64], ⟨29, true, (64689/500000)⟩⟩, ⟨.polynomial 54, [105, 13, 38, 6, 75], ⟨123, true, (49799/200000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (49799/200000)⟩, ⟨29, true, (64689/500000)⟩, ⟨569, true, (152771/500000)⟩, ⟨489, true, (90159/250000)⟩, ⟨139, true, (351311/1000000)⟩, ⟨138, true, (151331/500000)⟩, ⟨349, true, (476637/1000000)⟩, ⟨235, true, (12809/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [93, 5, 91, 14, 51], ⟨358, true, (152191/1000000)⟩⟩, ⟨.polynomial 6, [92, 5, 7, 6, 52], ⟨389, true, (245397/1000000)⟩⟩, ⟨.polynomial 57, [98, 5, 44, 87, 67], ⟨148, true, (152561/500000)⟩⟩, ⟨.polynomial 84, [35, 6, 45, 87, 68], ⟨478, true, (35267/200000)⟩⟩, ⟨.polynomial 8, [108, 87, 104, 18, 76], ⟨357, true, (6623/31250)⟩⟩, ⟨.polynomial 85, [44, 93, 14, 97, 64], ⟨14, true, (353149/1000000)⟩⟩, ⟨.polynomial 58, [45, 89, 15, 23, 65], ⟨17, true, (197811/1000000)⟩⟩, ⟨.polynomial 59, [102, 9, 101, 37, 34], ⟨269, true, (92849/500000)⟩⟩]
def state20 : List Endpoint := [⟨269, true, (92849/500000)⟩, ⟨17, true, (197811/1000000)⟩, ⟨14, true, (353149/1000000)⟩, ⟨357, true, (6623/31250)⟩, ⟨478, true, (35267/200000)⟩, ⟨148, true, (152561/500000)⟩, ⟨389, true, (245397/1000000)⟩, ⟨358, true, (152191/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [98, 10, 97, 46, 60], ⟨356, true, (96291/500000)⟩⟩, ⟨.polynomial 86, [41, 92, 56, 95, 72], ⟨457, true, (94211/1000000)⟩⟩, ⟨.polynomial 87, [27, 94, 55, 96, 35], ⟨179, true, (101469/1000000)⟩⟩, ⟨.polynomial 11, [12, 96, 110, 26, 84], ⟨129, true, (126553/1000000)⟩⟩, ⟨.polynomial 60, [27, 41, 4, 96, 67], ⟨279, true, (23951/125000)⟩⟩, ⟨.polynomial 61, [106, 6, 101, 35, 105, 113, 72], ⟨47, true, (28789/125000)⟩⟩, ⟨.polynomial 62, [28, 42, 23, 47, 53, 108, 90], ⟨126, true, (97079/500000)⟩⟩, ⟨.polynomial 63, [117, 105, 63, 54, 116, 29, 66], ⟨56, true, (206317/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (206317/1000000)⟩, ⟨126, true, (97079/500000)⟩, ⟨47, true, (28789/125000)⟩, ⟨279, true, (23951/125000)⟩, ⟨129, true, (126553/1000000)⟩, ⟨179, true, (101469/1000000)⟩, ⟨457, true, (94211/1000000)⟩, ⟨356, true, (96291/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [117, 20, 46, 55, 26, 106, 67], ⟨69, true, (34893/125000)⟩⟩, ⟨.polynomial 65, [112, 22, 57, 17, 59, 107, 68], ⟨268, true, (25673/200000)⟩⟩, ⟨.polynomial 88, [60, 107, 21, 51, 33, 49, 79], ⟨346, true, (683/4000)⟩⟩, ⟨.polynomial 66, [63, 108, 113, 25, 114, 62, 86], ⟨456, true, (161569/1000000)⟩⟩, ⟨.polynomial 89, [34, 121, 29, 1, 59, 0, 96], ⟨146, true, (109393/500000)⟩⟩, ⟨.polynomial 68, [34, 104, 117, 121, 126, 11, 95], ⟨257, true, (2072/15625)⟩⟩, ⟨.polynomial 90, [62, 104, 68, 12, 25, 59, 77], ⟨578, true, (4869/31250)⟩⟩, ⟨.polynomial 69, [114, 12, 26, 40, 21, 109, 83], ⟨178, true, (108857/500000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (108857/500000)⟩, ⟨578, true, (4869/31250)⟩, ⟨257, true, (2072/15625)⟩, ⟨146, true, (109393/500000)⟩, ⟨456, true, (161569/1000000)⟩, ⟨346, true, (683/4000)⟩, ⟨268, true, (25673/200000)⟩, ⟨69, true, (34893/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨178, true, (108857/500000)⟩, ⟨578, true, (4869/31250)⟩, ⟨257, true, (2072/15625)⟩, ⟨146, true, (109393/500000)⟩, ⟨456, true, (161569/1000000)⟩, ⟨346, true, (683/4000)⟩, ⟨268, true, (25673/200000)⟩, ⟨69, true, (34893/125000)⟩, ⟨56, true, (206317/1000000)⟩, ⟨126, true, (97079/500000)⟩, ⟨47, true, (28789/125000)⟩, ⟨279, true, (23951/125000)⟩, ⟨129, true, (126553/1000000)⟩, ⟨179, true, (101469/1000000)⟩, ⟨457, true, (94211/1000000)⟩, ⟨356, true, (96291/500000)⟩, ⟨17, true, (197811/1000000)⟩, ⟨14, true, (353149/1000000)⟩, ⟨357, true, (6623/31250)⟩, ⟨478, true, (35267/200000)⟩, ⟨148, true, (152561/500000)⟩, ⟨389, true, (245397/1000000)⟩, ⟨358, true, (152191/1000000)⟩, ⟨139, true, (351311/1000000)⟩, ⟨138, true, (151331/500000)⟩, ⟨18, true, (186681/500000)⟩, ⟨48, true, (372981/1000000)⟩, ⟨34, true, (419151/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (725169/1000000)⟩, ⟨249, true, (722089/1000000)⟩, ⟨137, true, (92853/250000)⟩, ⟨378, true, (171299/1000000)⟩, ⟨78, true, (197389/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (175259/500000)⟩, ⟨368, true, (58331/500000)⟩, ⟨236, true, (6329/50000)⟩, ⟨169, true, (165311/1000000)⟩, ⟨13, true, (17903/50000)⟩, ⟨468, true, (186981/1000000)⟩, ⟨379, true, (67757/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (78895168479/500000000000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 32, 35, 36, 37, 38, 39, 41, 44, 45, 52, 54, 55, 57, 60, 63, 64, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [82, 71, 77, 36, 29, 40, 42], ⟨568, true, (62807/250000)⟩⟩, ⟨.polynomial 71, [21, 79, 25, 36, 81, 39, 43], ⟨689, true, (10391/50000)⟩⟩, ⟨.polynomial 91, [29, 15, 19, 43, 41, 76, 44], ⟨79, true, (171549/1000000)⟩⟩, ⟨.polynomial 72, [32, 73, 27, 75, 25, 16, 48], ⟨379, true, (137691/1000000)⟩⟩, ⟨.polynomial 73, [95, 94, 9], ⟨34, true, (21077/50000)⟩⟩, ⟨.polynomial 74, [15, 2, 79], ⟨49, true, (494861/1000000)⟩⟩, ⟨.polynomial 25, [95, 22, 79], ⟨15, true, (383811/1000000)⟩⟩, ⟨.polynomial 75, [15, 94, 6], ⟨58, true, (110109/200000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (110109/200000)⟩, ⟨15, true, (383811/1000000)⟩, ⟨49, true, (494861/1000000)⟩, ⟨34, true, (21077/50000)⟩, ⟨379, true, (137691/1000000)⟩, ⟨79, true, (171549/1000000)⟩, ⟨689, true, (10391/50000)⟩, ⟨568, true, (62807/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 76, [95, 15, 6], ⟨89, true, (144991/250000)⟩⟩, ⟨.polynomial 77, [46, 92, 24], ⟨235, true, (206081/500000)⟩⟩, ⟨.polynomial 78, [94, 93, 14], ⟨245, true, (347569/1000000)⟩⟩, ⟨.polynomial 27, [29, 7, 83], ⟨359, true, (442627/1000000)⟩⟩, ⟨.polynomial 92, [26, 87, 85], ⟨145, true, (280211/1000000)⟩⟩, ⟨.polynomial 93, [88, 87, 26], ⟨149, true, (287469/1000000)⟩⟩, ⟨.polynomial 31, [33, 88, 84], ⟨489, true, (72467/200000)⟩⟩, ⟨.polynomial 80, [88, 16, 15], ⟨158, true, (233261/500000)⟩⟩]
def state24 : List Endpoint := [⟨158, true, (233261/500000)⟩, ⟨489, true, (72467/200000)⟩, ⟨149, true, (287469/1000000)⟩, ⟨145, true, (280211/1000000)⟩, ⟨359, true, (442627/1000000)⟩, ⟨245, true, (347569/1000000)⟩, ⟨235, true, (206081/500000)⟩, ⟨89, true, (144991/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 81, [42, 85], ⟨248, true, (196327/1000000)⟩⟩, ⟨.polynomial 36, [2, 63], ⟨468, true, (95477/500000)⟩⟩, ⟨.polynomial 38, [11], ⟨13, true, (383811/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (719789/1000000)⟩⟩, ⟨.polynomial 82, [49], ⟨345, false, (274831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [88, 26, 111, 112, 14, 50, 8], ⟨156, true, (72171/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [89, 27, 112, 113, 111, 40, 36], ⟨567, true, (108361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [90, 28, 113, 114, 111, 46, 9], ⟨169, true, (167689/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (167689/1000000)⟩, ⟨567, true, (108361/1000000)⟩, ⟨156, true, (72171/200000)⟩, ⟨345, false, (274831/1000000)⟩, ⟨134, false, (719789/1000000)⟩, ⟨13, true, (383811/1000000)⟩, ⟨468, true, (95477/500000)⟩, ⟨248, true, (196327/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 102, 31, 115, 57, 56, 94], ⟨678, true, (77777/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 98, 41, 114, 59, 108, 34], ⟨267, true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [89, 99, 42, 115, 21, 108, 107], ⟨347, true, (62169/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [90, 100, 43, 116, 19, 11], ⟨578, true, (39837/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [89, 27, 115, 36, 122, 18, 114], ⟨236, true, (12703/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [89, 101, 26, 118, 57, 18, 59], ⟨247, true, (378471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 33, 39, 114, 116, 110, 54], ⟨368, true, (116939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [87, 105, 42, 1, 87], ⟨279, false, (196873/500000)⟩⟩]
def state26 : List Endpoint := [⟨279, false, (196873/500000)⟩, ⟨368, true, (116939/1000000)⟩, ⟨247, true, (378471/1000000)⟩, ⟨236, true, (12703/100000)⟩, ⟨578, true, (39837/250000)⟩, ⟨347, true, (62169/250000)⟩, ⟨267, true, (28273/250000)⟩, ⟨678, true, (77777/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [88, 106, 43, 2, 15, 17], ⟨478, true, (89799/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [86, 104, 39, 42, 63, 19, 18], ⟨469, true, (179793/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [87, 105, 40, 43, 45, 47, 104], ⟨679, true, (106461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 38, 114, 40, 129, 63, 128], ⟨26, true, (120531/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [86, 14, 115, 51, 15, 84], ⟨456, false, (326311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [87, 110, 68, 55, 18, 30], ⟨17, true, (51799/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [88, 111, 69, 56, 17, 18], ⟨347, false, (28117/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [87, 112, 114, 53, 34, 131, 20], ⟨37, true, (110603/250000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (110603/250000)⟩, ⟨347, false, (28117/62500)⟩, ⟨17, true, (51799/250000)⟩, ⟨456, false, (326311/1000000)⟩, ⟨26, true, (120531/1000000)⟩, ⟨679, true, (106461/1000000)⟩, ⟨469, true, (179793/500000)⟩, ⟨478, true, (89799/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, true, (110603/250000)⟩, ⟨347, false, (28117/62500)⟩, ⟨17, true, (51799/250000)⟩, ⟨456, false, (326311/1000000)⟩, ⟨26, true, (120531/1000000)⟩, ⟨679, true, (106461/1000000)⟩, ⟨469, true, (179793/500000)⟩, ⟨478, true, (89799/500000)⟩, ⟨279, false, (196873/500000)⟩, ⟨368, true, (116939/1000000)⟩, ⟨247, true, (378471/1000000)⟩, ⟨236, true, (12703/100000)⟩, ⟨578, true, (39837/250000)⟩, ⟨347, true, (62169/250000)⟩, ⟨267, true, (28273/250000)⟩, ⟨678, true, (77777/500000)⟩, ⟨169, true, (167689/1000000)⟩, ⟨567, true, (108361/1000000)⟩, ⟨156, true, (72171/200000)⟩, ⟨134, false, (719789/1000000)⟩, ⟨13, true, (383811/1000000)⟩, ⟨468, true, (95477/500000)⟩, ⟨248, true, (196327/1000000)⟩, ⟨149, true, (287469/1000000)⟩, ⟨145, true, (280211/1000000)⟩, ⟨359, true, (442627/1000000)⟩, ⟨245, true, (347569/1000000)⟩, ⟨89, true, (144991/250000)⟩, ⟨49, true, (494861/1000000)⟩, ⟨34, true, (21077/50000)⟩, ⟨379, true, (137691/1000000)⟩, ⟨568, true, (62807/250000)⟩, ⟨257, true, (2072/15625)⟩, ⟨456, true, (161569/1000000)⟩, ⟨268, true, (25673/200000)⟩, ⟨129, true, (126553/1000000)⟩, ⟨179, true, (101469/1000000)⟩, ⟨356, true, (96291/500000)⟩, ⟨389, true, (245397/1000000)⟩, ⟨139, true, (351311/1000000)⟩, ⟨138, true, (151331/500000)⟩, ⟨18, true, (186681/500000)⟩, ⟨48, true, (372981/1000000)⟩, ⟨135, true, (725169/1000000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 31, 34, 35, 36, 39, 42, 44, 46, 52, 53, 55, 61, 63, 64, 65, 66, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 36, 75, 76, 42, 41, 27], ⟨78, true, (418811/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [49, 37, 76, 77, 20, 51], ⟨137, false, (263641/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [50, 38, 77, 78, 82, 42, 40], ⟨378, true, (173019/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 74, 76, 15, 46, 43, 42], ⟨137, true, (46853/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 75, 77, 16, 41, 13, 82], ⟨367, true, (5531/50000)⟩⟩, ⟨.polynomial 41, [19, 10], ⟨249, true, (726403/1000000)⟩⟩, ⟨.polynomial 42, [1, 23], ⟨135, true, (725831/1000000)⟩⟩, ⟨.polynomial 43, [11, 97, 91], ⟨24, true, (306531/1000000)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (306531/1000000)⟩, ⟨135, true, (725831/1000000)⟩, ⟨249, true, (726403/1000000)⟩, ⟨367, true, (5531/50000)⟩, ⟨137, true, (46853/125000)⟩, ⟨378, true, (173019/1000000)⟩, ⟨137, false, (263641/500000)⟩, ⟨78, true, (418811/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [98, 95, 29], ⟨48, true, (188477/500000)⟩⟩, ⟨.polynomial 45, [98, 11, 83], ⟨15, true, (98299/250000)⟩⟩, ⟨.polynomial 47, [21, 93, 47], ⟨235, true, (103153/250000)⟩⟩, ⟨.polynomial 94, [25, 45, 26], ⟨278, true, (397011/1000000)⟩⟩, ⟨.polynomial 2, [25, 42, 87], ⟨349, true, (479367/1000000)⟩⟩, ⟨.polynomial 49, [92, 22, 85], ⟨138, true, (302939/1000000)⟩⟩, ⟨.polynomial 50, [93, 92, 30], ⟨139, true, (353689/1000000)⟩⟩, ⟨.polynomial 51, [22, 90, 86], ⟨489, true, (182799/500000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (182799/500000)⟩, ⟨139, true, (353689/1000000)⟩, ⟨138, true, (302939/1000000)⟩, ⟨349, true, (479367/1000000)⟩, ⟨278, true, (397011/1000000)⟩, ⟨235, true, (103153/250000)⟩, ⟨15, true, (98299/250000)⟩, ⟨48, true, (188477/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [33, 89, 21], ⟨569, true, (153911/500000)⟩⟩, ⟨.polynomial 4, [9, 52, 109, 11, 75], ⟨29, true, (13057/100000)⟩⟩, ⟨.polynomial 54, [111, 11, 38, 7, 85], ⟨123, true, (32819/125000)⟩⟩, ⟨.polynomial 95, [39, 14, 19, 98, 17], ⟨36, true, (158551/1000000)⟩⟩, ⟨.polynomial 5, [102, 6, 100, 13, 39], ⟨358, true, (76293/500000)⟩⟩, ⟨.polynomial 6, [101, 6, 8, 7, 40], ⟨389, true, (4949/20000)⟩⟩, ⟨.polynomial 57, [107, 6, 44, 45, 79], ⟨148, true, (311817/1000000)⟩⟩, ⟨.polynomial 96, [114, 47, 13, 105, 74], ⟨45, true, (67067/250000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (67067/250000)⟩, ⟨148, true, (311817/1000000)⟩, ⟨389, true, (4949/20000)⟩, ⟨358, true, (76293/500000)⟩, ⟨36, true, (158551/1000000)⟩, ⟨123, true, (32819/125000)⟩, ⟨29, true, (13057/100000)⟩, ⟨569, true, (153911/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [115, 98, 113, 17, 88], ⟨357, true, (5301/25000)⟩⟩, ⟨.polynomial 85, [45, 49, 15, 106, 76], ⟨14, true, (47239/125000)⟩⟩, ⟨.polynomial 97, [46, 44, 16, 105, 77], ⟨16, true, (203501/1000000)⟩⟩, ⟨.polynomial 58, [47, 101, 17, 23, 78], ⟨17, true, (26601/125000)⟩⟩, ⟨.polynomial 59, [112, 11, 111, 34, 31], ⟨269, true, (95107/500000)⟩⟩, ⟨.polynomial 10, [108, 12, 107, 47, 73], ⟨356, true, (195411/1000000)⟩⟩, ⟨.polynomial 86, [40, 104, 62, 106, 85], ⟨457, true, (1488/15625)⟩⟩, ⟨.polynomial 98, [41, 102, 19, 106, 39], ⟨478, true, (183163/1000000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (183163/1000000)⟩, ⟨457, true, (1488/15625)⟩, ⟨356, true, (195411/1000000)⟩, ⟨269, true, (95107/500000)⟩, ⟨17, true, (26601/125000)⟩, ⟨16, true, (203501/1000000)⟩, ⟨14, true, (47239/125000)⟩, ⟨357, true, (5301/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 87, [28, 107, 62, 108, 33], ⟨179, true, (105949/1000000)⟩⟩, ⟨.polynomial 11, [15, 56, 121, 27, 98], ⟨129, true, (128807/1000000)⟩⟩, ⟨.polynomial 60, [28, 39, 5, 109, 81], ⟨279, true, (196383/1000000)⟩⟩, ⟨.polynomial 61, [117, 7, 59, 35, 116, 124, 86], ⟨47, true, (238483/1000000)⟩⟩, ⟨.polynomial 62, [29, 40, 26, 47, 56, 119, 103], ⟨126, true, (100623/500000)⟩⟩, ⟨.polynomial 99, [29, 116, 121, 57, 127, 18, 56], ⟨26, true, (61559/500000)⟩⟩, ⟨.polynomial 63, [14, 117, 71, 58, 128, 31, 57], ⟨56, true, (42919/200000)⟩⟩, ⟨.polynomial 64, [129, 24, 45, 59, 67, 118, 58], ⟨69, true, (301377/1000000)⟩⟩]
def state32 : List Endpoint := [⟨69, true, (301377/1000000)⟩, ⟨56, true, (42919/200000)⟩, ⟨26, true, (61559/500000)⟩, ⟨126, true, (100623/500000)⟩, ⟨47, true, (238483/1000000)⟩, ⟨279, true, (196383/1000000)⟩, ⟨129, true, (128807/1000000)⟩, ⟨179, true, (105949/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨69, true, (301377/1000000)⟩, ⟨56, true, (42919/200000)⟩, ⟨26, true, (61559/500000)⟩, ⟨126, true, (100623/500000)⟩, ⟨47, true, (238483/1000000)⟩, ⟨279, true, (196383/1000000)⟩, ⟨129, true, (128807/1000000)⟩, ⟨179, true, (105949/1000000)⟩, ⟨478, true, (183163/1000000)⟩, ⟨457, true, (1488/15625)⟩, ⟨356, true, (195411/1000000)⟩, ⟨17, true, (26601/125000)⟩, ⟨16, true, (203501/1000000)⟩, ⟨14, true, (47239/125000)⟩, ⟨357, true, (5301/25000)⟩, ⟨148, true, (311817/1000000)⟩, ⟨389, true, (4949/20000)⟩, ⟨358, true, (76293/500000)⟩, ⟨36, true, (158551/1000000)⟩, ⟨123, true, (32819/125000)⟩, ⟨29, true, (13057/100000)⟩, ⟨489, true, (182799/500000)⟩, ⟨139, true, (353689/1000000)⟩, ⟨138, true, (302939/1000000)⟩, ⟨349, true, (479367/1000000)⟩, ⟨48, true, (188477/500000)⟩, ⟨24, true, (306531/1000000)⟩, ⟨135, true, (725831/1000000)⟩, ⟨249, true, (726403/1000000)⟩, ⟨367, true, (5531/50000)⟩, ⟨137, true, (46853/125000)⟩, ⟨378, true, (173019/1000000)⟩, ⟨137, false, (263641/500000)⟩, ⟨78, true, (418811/1000000)⟩, ⟨37, true, (110603/250000)⟩, ⟨469, true, (179793/500000)⟩, ⟨368, true, (116939/1000000)⟩, ⟨236, true, (12703/100000)⟩, ⟨678, true, (77777/500000)⟩, ⟨169, true, (167689/1000000)⟩, ⟨567, true, (108361/1000000)⟩, ⟨134, false, (719789/1000000)⟩, ⟨13, true, (383811/1000000)⟩, ⟨468, true, (95477/500000)⟩, ⟨248, true, (196327/1000000)⟩, ⟨145, true, (280211/1000000)⟩, ⟨359, true, (442627/1000000)⟩, ⟨245, true, (347569/1000000)⟩, ⟨49, true, (494861/1000000)⟩, ⟨34, true, (21077/50000)⟩, ⟨379, true, (137691/1000000)⟩, ⟨568, true, (62807/250000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨349, false, (38169897679/50000000000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨239, false, (725493/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 49, 51, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [92, 23, 43, 19, 44, 87, 41], ⟨268, true, (1677/12500)⟩⟩, ⟨.polynomial 100, [26, 87, 22, 19, 49, 37, 69], ⟨346, true, (43249/250000)⟩⟩, ⟨.polynomial 66, [49, 88, 93, 26, 94, 48, 69], ⟨456, true, (162743/1000000)⟩⟩, ⟨.polynomial 101, [45, 38, 25, 101, 99, 1, 77], ⟨146, true, (234313/1000000)⟩⟩, ⟨.polynomial 67, [44, 25, 42, 89, 55, 87, 59], ⟨578, true, (80029/500000)⟩⟩, ⟨.polynomial 102, [31, 86, 33, 102, 25, 14, 78], ⟨257, true, (132983/1000000)⟩⟩, ⟨.polynomial 69, [94, 13, 27, 36, 22, 90, 66], ⟨178, true, (111279/500000)⟩⟩, ⟨.polynomial 70, [97, 87, 52, 43, 34, 50, 48], ⟨568, true, (256133/1000000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (256133/1000000)⟩, ⟨178, true, (111279/500000)⟩, ⟨257, true, (132983/1000000)⟩, ⟨578, true, (80029/500000)⟩, ⟨146, true, (234313/1000000)⟩, ⟨456, true, (162743/1000000)⟩, ⟨346, true, (43249/250000)⟩, ⟨268, true, (1677/12500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [23, 94, 31, 43, 96, 47, 49], ⟨689, true, (106647/500000)⟩⟩, ⟨.polynomial 91, [58, 16, 22, 59, 51, 92, 50], ⟨79, true, (18393/100000)⟩⟩, ⟨.polynomial 72, [37, 89, 33, 91, 27, 17, 64], ⟨379, true, (138697/1000000)⟩⟩, ⟨.polynomial 103, [112, 88, 53], ⟨123, true, (27581/100000)⟩⟩, ⟨.polynomial 104, [14, 110, 104], ⟨24, true, (154559/500000)⟩⟩, ⟨.polynomial 73, [31, 111, 11], ⟨34, true, (424547/1000000)⟩⟩, ⟨.polynomial 74, [18, 4, 97], ⟨49, true, (515413/1000000)⟩⟩, ⟨.polynomial 25, [112, 26, 97], ⟨15, true, (49851/125000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (49851/125000)⟩, ⟨49, true, (515413/1000000)⟩, ⟨34, true, (424547/1000000)⟩, ⟨24, true, (154559/500000)⟩, ⟨123, true, (27581/100000)⟩, ⟨379, true, (138697/1000000)⟩, ⟨79, true, (18393/100000)⟩, ⟨689, true, (106647/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [17, 111, 8], ⟨58, true, (35233/62500)⟩⟩, ⟨.polynomial 26, [114, 7, 98], ⟨59, true, (36993/100000)⟩⟩, ⟨.polynomial 105, [30, 113, 98], ⟨18, true, (389501/1000000)⟩⟩, ⟨.polynomial 76, [114, 19, 10], ⟨89, true, (607671/1000000)⟩⟩, ⟨.polynomial 77, [57, 111, 30], ⟨235, true, (415441/1000000)⟩⟩, ⟨.polynomial 78, [113, 112, 18], ⟨245, true, (348743/1000000)⟩⟩, ⟨.polynomial 92, [31, 106, 104], ⟨145, true, (17577/62500)⟩⟩, ⟨.polynomial 93, [107, 106, 30], ⟨149, true, (291949/1000000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (291949/1000000)⟩, ⟨145, true, (17577/62500)⟩, ⟨245, true, (348743/1000000)⟩, ⟨235, true, (415441/1000000)⟩, ⟨89, true, (607671/1000000)⟩, ⟨18, true, (389501/1000000)⟩, ⟨59, true, (36993/100000)⟩, ⟨58, true, (35233/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [32, 107, 103], ⟨489, true, (369163/1000000)⟩⟩, ⟨.polynomial 80, [107, 20, 18], ⟨158, true, (14863/31250)⟩⟩, ⟨.polynomial 81, [51, 104], ⟨248, true, (99209/500000)⟩⟩, ⟨.polynomial 36, [2, 82], ⟨468, true, (24319/125000)⟩⟩, ⟨.polynomial 38, [12], ⟨13, true, (49851/125000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (44923/62500)⟩⟩, ⟨.polynomial 82, [57], ⟨345, false, (274169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [107, 29, 129, 49, 15, 58, 8], ⟨156, true, (365449/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (365449/1000000)⟩, ⟨345, false, (274169/1000000)⟩, ⟨134, false, (44923/62500)⟩, ⟨13, true, (49851/125000)⟩, ⟨468, true, (24319/125000)⟩, ⟨248, true, (99209/500000)⟩, ⟨158, true, (14863/31250)⟩, ⟨489, true, (369163/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨156, true, (365449/1000000)⟩, ⟨345, false, (274169/1000000)⟩, ⟨134, false, (44923/62500)⟩, ⟨13, true, (49851/125000)⟩, ⟨468, true, (24319/125000)⟩, ⟨248, true, (99209/500000)⟩, ⟨158, true, (14863/31250)⟩, ⟨489, true, (369163/1000000)⟩, ⟨149, true, (291949/1000000)⟩, ⟨145, true, (17577/62500)⟩, ⟨245, true, (348743/1000000)⟩, ⟨235, true, (415441/1000000)⟩, ⟨89, true, (607671/1000000)⟩, ⟨18, true, (389501/1000000)⟩, ⟨59, true, (36993/100000)⟩, ⟨58, true, (35233/62500)⟩, ⟨15, true, (49851/125000)⟩, ⟨49, true, (515413/1000000)⟩, ⟨34, true, (424547/1000000)⟩, ⟨24, true, (154559/500000)⟩, ⟨123, true, (27581/100000)⟩, ⟨379, true, (138697/1000000)⟩, ⟨79, true, (18393/100000)⟩, ⟨568, true, (256133/1000000)⟩, ⟨257, true, (132983/1000000)⟩, ⟨146, true, (234313/1000000)⟩, ⟨456, true, (162743/1000000)⟩, ⟨346, true, (43249/250000)⟩, ⟨268, true, (1677/12500)⟩, ⟨69, true, (301377/1000000)⟩, ⟨56, true, (42919/200000)⟩, ⟨26, true, (61559/500000)⟩, ⟨126, true, (100623/500000)⟩, ⟨279, true, (196383/1000000)⟩, ⟨129, true, (128807/1000000)⟩, ⟨179, true, (105949/1000000)⟩, ⟨457, true, (1488/15625)⟩, ⟨356, true, (195411/1000000)⟩, ⟨17, true, (26601/125000)⟩, ⟨357, true, (5301/25000)⟩, ⟨389, true, (4949/20000)⟩, ⟨36, true, (158551/1000000)⟩, ⟨139, true, (353689/1000000)⟩, ⟨138, true, (302939/1000000)⟩, ⟨48, true, (188477/500000)⟩, ⟨135, true, (725831/1000000)⟩, ⟨249, true, (726403/1000000)⟩, ⟨367, true, (5531/50000)⟩, ⟨137, true, (46853/125000)⟩, ⟨378, true, (173019/1000000)⟩, ⟨137, false, (263641/500000)⟩, ⟨78, true, (418811/1000000)⟩, ⟨37, true, (110603/250000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 48, 50, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 27, 97, 41, 96, 39, 36], ⟨567, true, (108597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 28, 98, 42, 39, 49, 84], ⟨167, true, (78539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [77, 29, 99, 43, 97, 44, 10], ⟨169, true, (84581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 88, 32, 44, 54, 52, 81], ⟨678, true, (80593/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 85, 42, 100, 35, 94, 36], ⟨267, true, (57339/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 86, 43, 101, 23, 94, 93], ⟨347, true, (249147/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 87, 44, 102, 21, 12], ⟨578, true, (81419/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 30, 101, 37, 107, 18, 100], ⟨236, true, (127379/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (127379/1000000)⟩, ⟨578, true, (81419/500000)⟩, ⟨347, true, (249147/1000000)⟩, ⟨267, true, (57339/500000)⟩, ⟨678, true, (80593/500000)⟩, ⟨169, true, (84581/500000)⟩, ⟨167, true, (78539/500000)⟩, ⟨567, true, (108597/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 88, 30, 104, 27, 18, 54], ⟨247, true, (381963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 34, 41, 100, 102, 96, 52], ⟨368, true, (116971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [75, 92, 43, 1, 75], ⟨279, false, (195127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [76, 93, 44, 2, 16, 18], ⟨478, true, (184299/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 91, 40, 44, 58, 20, 19], ⟨469, true, (182681/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [75, 92, 41, 45, 46, 48, 91], ⟨679, true, (13487/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [74, 14, 100, 51, 15, 72], ⟨456, false, (40639/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [75, 96, 63, 54, 18, 31], ⟨17, true, (108437/500000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (108437/500000)⟩, ⟨456, false, (40639/125000)⟩, ⟨679, true, (13487/125000)⟩, ⟨469, true, (182681/500000)⟩, ⟨478, true, (184299/1000000)⟩, ⟨279, false, (195127/500000)⟩, ⟨368, true, (116971/1000000)⟩, ⟨247, true, (381963/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [76, 97, 64, 55, 17, 18], ⟨347, false, (223677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [67, 15, 64, 103, 20, 69], ⟨36, true, (80849/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 99, 101, 54, 36, 116, 21], ⟨37, true, (45179/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [76, 54, 101, 102, 63, 32, 31], ⟨78, true, (215359/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [77, 55, 102, 103, 22, 79], ⟨137, false, (65839/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [78, 56, 103, 104, 108, 64, 61], ⟨378, true, (86767/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [76, 100, 102, 15, 67, 65, 64], ⟨137, true, (375941/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [77, 101, 103, 16, 60, 13, 108], ⟨367, true, (27757/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (27757/250000)⟩, ⟨137, true, (375941/1000000)⟩, ⟨378, true, (86767/500000)⟩, ⟨137, false, (65839/125000)⟩, ⟨78, true, (215359/500000)⟩, ⟨37, true, (45179/100000)⟩, ⟨36, true, (80849/500000)⟩, ⟨347, false, (223677/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (27757/250000)⟩, ⟨137, true, (375941/1000000)⟩, ⟨378, true, (86767/500000)⟩, ⟨137, false, (65839/125000)⟩, ⟨78, true, (215359/500000)⟩, ⟨37, true, (45179/100000)⟩, ⟨36, true, (80849/500000)⟩, ⟨347, false, (223677/500000)⟩, ⟨17, true, (108437/500000)⟩, ⟨456, false, (40639/125000)⟩, ⟨679, true, (13487/125000)⟩, ⟨469, true, (182681/500000)⟩, ⟨478, true, (184299/1000000)⟩, ⟨279, false, (195127/500000)⟩, ⟨368, true, (116971/1000000)⟩, ⟨247, true, (381963/1000000)⟩, ⟨236, true, (127379/1000000)⟩, ⟨578, true, (81419/500000)⟩, ⟨347, true, (249147/1000000)⟩, ⟨267, true, (57339/500000)⟩, ⟨678, true, (80593/500000)⟩, ⟨169, true, (84581/500000)⟩, ⟨567, true, (108597/1000000)⟩, ⟨156, true, (365449/1000000)⟩, ⟨134, false, (44923/62500)⟩, ⟨13, true, (49851/125000)⟩, ⟨468, true, (24319/125000)⟩, ⟨248, true, (99209/500000)⟩, ⟨149, true, (291949/1000000)⟩, ⟨145, true, (17577/62500)⟩, ⟨245, true, (348743/1000000)⟩, ⟨59, true, (36993/100000)⟩, ⟨49, true, (515413/1000000)⟩, ⟨24, true, (154559/500000)⟩, ⟨123, true, (27581/100000)⟩, ⟨379, true, (138697/1000000)⟩, ⟨568, true, (256133/1000000)⟩, ⟨257, true, (132983/1000000)⟩, ⟨456, true, (162743/1000000)⟩, ⟨346, true, (43249/250000)⟩, ⟨268, true, (1677/12500)⟩, ⟨56, true, (42919/200000)⟩, ⟨26, true, (61559/500000)⟩, ⟨129, true, (128807/1000000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 32, 33, 34, 38, 41, 43, 44, 45, 47, 48, 50, 51, 52, 54, 55, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [19, 10], ⟨249, true, (45589/62500)⟩⟩, ⟨.polynomial 42, [1, 23], ⟨135, true, (29059/40000)⟩⟩, ⟨.polynomial 0, [8, 90, 41], ⟨34, true, (213847/500000)⟩⟩, ⟨.polynomial 44, [91, 88, 29], ⟨48, true, (47569/125000)⟩⟩, ⟨.polynomial 45, [91, 12, 76], ⟨15, true, (201437/500000)⟩⟩, ⟨.polynomial 94, [24, 45, 25], ⟨278, true, (51253/125000)⟩⟩, ⟨.polynomial 2, [24, 41, 79], ⟨349, true, (120211/250000)⟩⟩, ⟨.polynomial 49, [84, 21, 77], ⟨138, true, (302971/1000000)⟩⟩]
def state40 : List Endpoint := [⟨138, true, (302971/1000000)⟩, ⟨349, true, (120211/250000)⟩, ⟨278, true, (51253/125000)⟩, ⟨15, true, (201437/500000)⟩, ⟨48, true, (47569/125000)⟩, ⟨34, true, (213847/500000)⟩, ⟨135, true, (29059/40000)⟩, ⟨249, true, (45589/62500)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [85, 84, 29], ⟨139, true, (177581/500000)⟩⟩, ⟨.polynomial 51, [21, 82, 78], ⟨489, true, (370299/1000000)⟩⟩, ⟨.polynomial 53, [32, 81, 20], ⟨569, true, (309493/1000000)⟩⟩, ⟨.polynomial 106, [28, 82, 80], ⟨589, true, (174419/500000)⟩⟩, ⟨.polynomial 4, [45, 55, 102, 11, 69], ⟨29, true, (132173/1000000)⟩⟩, ⟨.polynomial 95, [38, 13, 18, 90, 16], ⟨36, true, (163837/1000000)⟩⟩, ⟨.polynomial 5, [94, 6, 92, 12, 38], ⟨358, true, (38223/250000)⟩⟩, ⟨.polynomial 6, [93, 6, 8, 7, 39], ⟨389, true, (62159/250000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (62159/250000)⟩, ⟨358, true, (38223/250000)⟩, ⟨36, true, (163837/1000000)⟩, ⟨29, true, (132173/1000000)⟩, ⟨589, true, (174419/500000)⟩, ⟨569, true, (309493/1000000)⟩, ⟨489, true, (370299/1000000)⟩, ⟨139, true, (177581/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [99, 6, 43, 44, 72], ⟨148, true, (31671/100000)⟩⟩, ⟨.polynomial 96, [106, 46, 12, 97, 68], ⟨45, true, (33823/125000)⟩⟩, ⟨.polynomial 8, [107, 90, 105, 16, 80], ⟨357, true, (10607/50000)⟩⟩, ⟨.polynomial 85, [44, 48, 14, 98, 70], ⟨14, true, (77899/200000)⟩⟩, ⟨.polynomial 97, [45, 43, 15, 97, 71], ⟨16, true, (26621/125000)⟩⟩, ⟨.polynomial 58, [46, 93, 16, 22, 72], ⟨17, true, (219169/1000000)⟩⟩, ⟨.polynomial 59, [104, 11, 103, 33, 31], ⟨269, true, (38609/200000)⟩⟩, ⟨.polynomial 10, [100, 12, 99, 46, 67], ⟨356, true, (197241/1000000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (197241/1000000)⟩, ⟨269, true, (38609/200000)⟩, ⟨17, true, (219169/1000000)⟩, ⟨16, true, (26621/125000)⟩, ⟨14, true, (77899/200000)⟩, ⟨357, true, (10607/50000)⟩, ⟨45, true, (33823/125000)⟩, ⟨148, true, (31671/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 86, [39, 96, 61, 98, 78], ⟨457, true, (95953/1000000)⟩⟩, ⟨.polynomial 98, [40, 94, 19, 98, 38], ⟨478, true, (37747/200000)⟩⟩, ⟨.polynomial 87, [27, 99, 61, 100, 33], ⟨179, true, (106987/1000000)⟩⟩, ⟨.polynomial 11, [14, 55, 113, 26, 90], ⟨129, true, (65221/500000)⟩⟩, ⟨.polynomial 60, [27, 38, 5, 101, 75], ⟨279, true, (39951/200000)⟩⟩, ⟨.polynomial 107, [106, 60, 105, 24, 20, 70, 94], ⟨169, true, (86069/500000)⟩⟩, ⟨.polynomial 61, [110, 8, 59, 35, 109, 117, 81], ⟨47, true, (243107/1000000)⟩⟩, ⟨.polynomial 62, [29, 73, 26, 47, 56, 112, 96], ⟨126, true, (103367/500000)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (103367/500000)⟩, ⟨47, true, (243107/1000000)⟩, ⟨169, true, (86069/500000)⟩, ⟨279, true, (39951/200000)⟩, ⟨129, true, (65221/500000)⟩, ⟨179, true, (106987/1000000)⟩, ⟨478, true, (37747/200000)⟩, ⟨457, true, (95953/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 99, [65, 109, 114, 57, 120, 66, 56], ⟨26, true, (127283/1000000)⟩⟩, ⟨.polynomial 63, [15, 110, 71, 58, 121, 31, 57], ⟨56, true, (43861/200000)⟩⟩, ⟨.polynomial 64, [122, 25, 45, 59, 66, 111, 58], ⟨69, true, (157681/500000)⟩⟩, ⟨.polynomial 65, [117, 27, 61, 69, 62, 112, 59], ⟨268, true, (17441/125000)⟩⟩, ⟨.polynomial 100, [32, 112, 26, 22, 68, 50, 94], ⟨346, true, (44813/250000)⟩⟩, ⟨.polynomial 101, [62, 48, 28, 125, 123, 0, 101], ⟨146, true, (122429/500000)⟩⟩, ⟨.polynomial 67, [60, 28, 58, 113, 74, 111, 85], ⟨578, true, (163317/1000000)⟩⟩, ⟨.polynomial 102, [72, 110, 38, 126, 26, 14, 102], ⟨257, true, (66963/500000)⟩⟩]
def state44 : List Endpoint := [⟨257, true, (66963/500000)⟩, ⟨578, true, (163317/1000000)⟩, ⟨146, true, (122429/500000)⟩, ⟨346, true, (44813/250000)⟩, ⟨268, true, (17441/125000)⟩, ⟨69, true, (157681/500000)⟩, ⟨56, true, (43861/200000)⟩, ⟨26, true, (127283/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨257, true, (66963/500000)⟩, ⟨578, true, (163317/1000000)⟩, ⟨146, true, (122429/500000)⟩, ⟨346, true, (44813/250000)⟩, ⟨268, true, (17441/125000)⟩, ⟨69, true, (157681/500000)⟩, ⟨56, true, (43861/200000)⟩, ⟨26, true, (127283/1000000)⟩, ⟨126, true, (103367/500000)⟩, ⟨47, true, (243107/1000000)⟩, ⟨169, true, (86069/500000)⟩, ⟨279, true, (39951/200000)⟩, ⟨129, true, (65221/500000)⟩, ⟨179, true, (106987/1000000)⟩, ⟨478, true, (37747/200000)⟩, ⟨457, true, (95953/1000000)⟩, ⟨356, true, (197241/1000000)⟩, ⟨17, true, (219169/1000000)⟩, ⟨16, true, (26621/125000)⟩, ⟨14, true, (77899/200000)⟩, ⟨357, true, (10607/50000)⟩, ⟨148, true, (31671/100000)⟩, ⟨389, true, (62159/250000)⟩, ⟨358, true, (38223/250000)⟩, ⟨36, true, (163837/1000000)⟩, ⟨29, true, (132173/1000000)⟩, ⟨589, true, (174419/500000)⟩, ⟨489, true, (370299/1000000)⟩, ⟨138, true, (302971/1000000)⟩, ⟨278, true, (51253/125000)⟩, ⟨48, true, (47569/125000)⟩, ⟨34, true, (213847/500000)⟩, ⟨135, true, (29059/40000)⟩, ⟨249, true, (45589/62500)⟩, ⟨367, true, (27757/250000)⟩, ⟨137, true, (375941/1000000)⟩, ⟨378, true, (86767/500000)⟩, ⟨137, false, (65839/125000)⟩, ⟨78, true, (215359/500000)⟩, ⟨37, true, (45179/100000)⟩, ⟨469, true, (182681/500000)⟩, ⟨368, true, (116971/1000000)⟩, ⟨236, true, (127379/1000000)⟩, ⟨134, false, (44923/62500)⟩, ⟨13, true, (49851/125000)⟩, ⟨468, true, (24319/125000)⟩, ⟨149, true, (291949/1000000)⟩, ⟨145, true, (17577/62500)⟩, ⟨245, true, (348743/1000000)⟩, ⟨24, true, (154559/500000)⟩, ⟨379, true, (138697/1000000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 51, 54, 56, 64, 65, 66, 68, 69, 70, 73, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 108, [49, 13, 33, 17, 25, 81, 70], ⟨127, true, (62887/250000)⟩⟩, ⟨.polynomial 70, [87, 78, 48, 42, 33, 46, 44], ⟨568, true, (260483/1000000)⟩⟩, ⟨.polynomial 71, [23, 84, 30, 42, 86, 12, 45], ⟨689, true, (27157/125000)⟩⟩, ⟨.polynomial 109, [92, 79, 49, 32, 15, 17, 66], ⟨178, true, (114767/500000)⟩⟩, ⟨.polynomial 91, [35, 17, 23, 54, 48, 84, 47], ⟨79, true, (190421/1000000)⟩⟩, ⟨.polynomial 72, [37, 81, 33, 83, 28, 18, 58], ⟨379, true, (34753/250000)⟩⟩, ⟨.polynomial 110, [54, 3, 93, 33, 94, 32, 65], ⟨456, true, (164867/1000000)⟩⟩, ⟨.polynomial 103, [104, 81, 51], ⟨123, true, (290807/1000000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (290807/1000000)⟩, ⟨456, true, (164867/1000000)⟩, ⟨379, true, (34753/250000)⟩, ⟨79, true, (190421/1000000)⟩, ⟨178, true, (114767/500000)⟩, ⟨689, true, (27157/125000)⟩, ⟨568, true, (260483/1000000)⟩, ⟨127, true, (62887/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 104, [15, 102, 96], ⟨24, true, (313283/1000000)⟩⟩, ⟨.polynomial 73, [33, 103, 12], ⟨34, true, (436089/1000000)⟩⟩, ⟨.polynomial 74, [19, 5, 90], ⟨49, true, (8227/15625)⟩⟩, ⟨.polynomial 25, [104, 28, 90], ⟨15, true, (405169/1000000)⟩⟩, ⟨.polynomial 75, [18, 103, 10], ⟨58, true, (143197/250000)⟩⟩, ⟨.polynomial 26, [106, 8, 91], ⟨59, true, (376421/1000000)⟩⟩, ⟨.polynomial 105, [32, 105, 91], ⟨18, true, (49871/125000)⟩⟩, ⟨.polynomial 76, [106, 20, 12], ⟨89, true, (312809/500000)⟩⟩]
def state46 : List Endpoint := [⟨89, true, (312809/500000)⟩, ⟨18, true, (49871/125000)⟩, ⟨59, true, (376421/1000000)⟩, ⟨58, true, (143197/250000)⟩, ⟨15, true, (405169/1000000)⟩, ⟨49, true, (8227/15625)⟩, ⟨34, true, (436089/1000000)⟩, ⟨24, true, (313283/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 77, [58, 103, 32], ⟨235, true, (20881/50000)⟩⟩, ⟨.polynomial 78, [105, 104, 10], ⟨245, true, (350867/1000000)⟩⟩, ⟨.polynomial 111, [18, 17, 97], ⟨125, true, (239237/500000)⟩⟩, ⟨.polynomial 29, [102, 101, 29], ⟨139, true, (179069/500000)⟩⟩, ⟨.polynomial 92, [35, 101, 99], ⟨145, true, (281953/1000000)⟩⟩, ⟨.polynomial 93, [102, 101, 34], ⟨149, true, (292987/1000000)⟩⟩, ⟨.polynomial 31, [36, 102, 98], ⟨489, true, (74947/200000)⟩⟩, ⟨.polynomial 80, [102, 24, 19], ⟨158, true, (485851/1000000)⟩⟩]
def state47 : List Endpoint := [⟨158, true, (485851/1000000)⟩, ⟨489, true, (74947/200000)⟩, ⟨149, true, (292987/1000000)⟩, ⟨145, true, (281953/1000000)⟩, ⟨139, true, (179069/500000)⟩, ⟨125, true, (239237/500000)⟩, ⟨245, true, (350867/1000000)⟩, ⟨235, true, (20881/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 81, [54, 99], ⟨248, true, (25039/125000)⟩⟩, ⟨.polynomial 36, [2, 79], ⟨468, true, (197489/1000000)⟩⟩, ⟨.polynomial 38, [14], ⟨13, true, (405169/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (718047/1000000)⟩⟩, ⟨.polynomial 82, [60], ⟨345, false, (10941/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [102, 32, 123, 53, 17, 61, 8], ⟨156, true, (73709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [103, 33, 124, 54, 123, 50, 45], ⟨567, true, (108787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [104, 34, 125, 55, 48, 66, 112], ⟨167, true, (159799/1000000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (159799/1000000)⟩, ⟨567, true, (108787/1000000)⟩, ⟨156, true, (73709/200000)⟩, ⟨345, false, (10941/40000)⟩, ⟨134, false, (718047/1000000)⟩, ⟨13, true, (405169/1000000)⟩, ⟨468, true, (197489/1000000)⟩, ⟨248, true, (25039/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [103, 114, 37, 56, 70, 68, 108], ⟨678, true, (164179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [102, 112, 50, 126, 40, 120, 41], ⟨267, true, (11619/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [103, 113, 51, 127, 24, 120, 119], ⟨347, true, (50191/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [104, 114, 52, 128, 22, 11], ⟨578, true, (165861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [103, 34, 127, 42, 133, 19, 126], ⟨236, true, (31903/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [103, 115, 32, 130, 28, 19, 70], ⟨247, true, (48219/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [102, 40, 46, 126, 128, 122, 66], ⟨368, true, (4679/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [102, 119, 50, 1, 102], ⟨279, false, (77293/200000)⟩⟩]
def state49 : List Endpoint := [⟨279, false, (77293/200000)⟩, ⟨368, true, (4679/40000)⟩, ⟨247, true, (48219/125000)⟩, ⟨236, true, (31903/250000)⟩, ⟨578, true, (165861/1000000)⟩, ⟨347, true, (50191/200000)⟩, ⟨267, true, (11619/100000)⟩, ⟨678, true, (164179/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, false, (77293/200000)⟩, ⟨368, true, (4679/40000)⟩, ⟨247, true, (48219/125000)⟩, ⟨236, true, (31903/250000)⟩, ⟨578, true, (165861/1000000)⟩, ⟨347, true, (50191/200000)⟩, ⟨267, true, (11619/100000)⟩, ⟨678, true, (164179/1000000)⟩, ⟨167, true, (159799/1000000)⟩, ⟨567, true, (108787/1000000)⟩, ⟨156, true, (73709/200000)⟩, ⟨345, false, (10941/40000)⟩, ⟨134, false, (718047/1000000)⟩, ⟨13, true, (405169/1000000)⟩, ⟨468, true, (197489/1000000)⟩, ⟨248, true, (25039/125000)⟩, ⟨489, true, (74947/200000)⟩, ⟨149, true, (292987/1000000)⟩, ⟨145, true, (281953/1000000)⟩, ⟨139, true, (179069/500000)⟩, ⟨125, true, (239237/500000)⟩, ⟨245, true, (350867/1000000)⟩, ⟨89, true, (312809/500000)⟩, ⟨18, true, (49871/125000)⟩, ⟨59, true, (376421/1000000)⟩, ⟨58, true, (143197/250000)⟩, ⟨15, true, (405169/1000000)⟩, ⟨49, true, (8227/15625)⟩, ⟨34, true, (436089/1000000)⟩, ⟨24, true, (313283/1000000)⟩, ⟨123, true, (290807/1000000)⟩, ⟨456, true, (164867/1000000)⟩, ⟨379, true, (34753/250000)⟩, ⟨178, true, (114767/500000)⟩, ⟨257, true, (66963/500000)⟩, ⟨346, true, (44813/250000)⟩, ⟨268, true, (17441/125000)⟩, ⟨56, true, (43861/200000)⟩, ⟨26, true, (127283/1000000)⟩, ⟨126, true, (103367/500000)⟩, ⟨279, true, (39951/200000)⟩, ⟨129, true, (65221/500000)⟩, ⟨179, true, (106987/1000000)⟩, ⟨457, true, (95953/1000000)⟩, ⟨356, true, (197241/1000000)⟩, ⟨14, true, (77899/200000)⟩, ⟨357, true, (10607/50000)⟩, ⟨389, true, (62159/250000)⟩, ⟨138, true, (302971/1000000)⟩, ⟨48, true, (47569/125000)⟩, ⟨135, true, (29059/40000)⟩, ⟨249, true, (45589/62500)⟩, ⟨367, true, (27757/250000)⟩, ⟨137, true, (375941/1000000)⟩, ⟨137, false, (65839/125000)⟩, ⟨37, true, (45179/100000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 43, 44, 46, 47, 48, 51, 52, 53, 55, 56, 59, 60, 62, 68, 70, 72, 73, 74, 75, 77, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [65, 82, 36, 39, 51, 17, 16], ⟨469, true, (92107/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [66, 83, 37, 40, 41, 43, 82], ⟨679, true, (108589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [65, 12, 90, 46, 13, 63], ⟨456, false, (64843/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [66, 87, 56, 49, 16, 29], ⟨17, true, (220859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [67, 88, 57, 50, 15, 16], ⟨347, false, (446167/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [59, 13, 57, 93, 18, 60], ⟨36, true, (82589/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [60, 14, 58, 94, 18, 92], ⟨146, false, (423483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 91, 93, 50, 35, 107, 20], ⟨37, true, (91581/200000)⟩⟩]
def state50 : List Endpoint := [⟨37, true, (91581/200000)⟩, ⟨146, false, (423483/1000000)⟩, ⟨36, true, (82589/500000)⟩, ⟨347, false, (446167/1000000)⟩, ⟨17, true, (220859/1000000)⟩, ⟨456, false, (64843/200000)⟩, ⟨679, true, (108589/1000000)⟩, ⟨469, true, (92107/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 50, 93, 94, 57, 31, 30], ⟨78, true, (6856/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [69, 51, 94, 95, 21, 71], ⟨137, false, (52631/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [70, 52, 95, 96, 99, 58, 57], ⟨378, true, (173803/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 92, 94, 15, 61, 59, 30], ⟨137, true, (377419/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 93, 95, 16, 56, 13, 99], ⟨367, true, (11129/100000)⟩⟩, ⟨.polynomial 41, [19, 11], ⟨249, true, (731629/1000000)⟩⟩, ⟨.polynomial 42, [1, 23], ⟨135, true, (726927/1000000)⟩⟩, ⟨.polynomial 0, [9, 114, 50], ⟨34, true, (43743/100000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (43743/100000)⟩, ⟨135, true, (726927/1000000)⟩, ⟨249, true, (731629/1000000)⟩, ⟨367, true, (11129/100000)⟩, ⟨137, true, (377419/1000000)⟩, ⟨378, true, (173803/1000000)⟩, ⟨137, false, (52631/100000)⟩, ⟨78, true, (6856/15625)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [115, 112, 30], ⟨48, true, (383489/1000000)⟩⟩, ⟨.polynomial 45, [115, 13, 101], ⟨15, true, (406859/1000000)⟩⟩, ⟨.polynomial 94, [24, 54, 25], ⟨278, true, (419897/1000000)⟩⟩, ⟨.polynomial 2, [24, 51, 104], ⟨349, true, (482967/1000000)⟩⟩, ⟨.polynomial 49, [108, 21, 102], ⟨138, true, (12119/40000)⟩⟩, ⟨.polynomial 112, [105, 25, 54], ⟨158, true, (97679/200000)⟩⟩, ⟨.polynomial 53, [31, 105, 20], ⟨569, true, (38797/125000)⟩⟩, ⟨.polynomial 106, [27, 106, 104], ⟨589, true, (351861/1000000)⟩⟩]
def state52 : List Endpoint := [⟨589, true, (351861/1000000)⟩, ⟨569, true, (38797/125000)⟩, ⟨158, true, (97679/200000)⟩, ⟨138, true, (12119/40000)⟩, ⟨349, true, (482967/1000000)⟩, ⟨278, true, (419897/1000000)⟩, ⟨15, true, (406859/1000000)⟩, ⟨48, true, (383489/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [53, 65, 125, 10, 93], ⟨29, true, (8357/62500)⟩⟩, ⟨.polynomial 95, [38, 12, 17, 113, 15], ⟨36, true, (166587/1000000)⟩⟩, ⟨.polynomial 5, [117, 5, 115, 11, 38], ⟨358, true, (30621/200000)⟩⟩, ⟨.polynomial 6, [116, 46, 7, 6, 39], ⟨389, true, (250169/1000000)⟩⟩, ⟨.polynomial 113, [57, 46, 73, 49, 97], ⟨45, true, (138119/500000)⟩⟩, ⟨.polynomial 57, [123, 45, 44, 46, 97], ⟨148, true, (320581/1000000)⟩⟩, ⟨.polynomial 8, [130, 114, 128, 15, 104], ⟨357, true, (212211/1000000)⟩⟩, ⟨.polynomial 9, [129, 9, 56, 115, 105], ⟨578, true, (8313/50000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (8313/50000)⟩, ⟨357, true, (212211/1000000)⟩, ⟨148, true, (320581/1000000)⟩, ⟨45, true, (138119/500000)⟩, ⟨389, true, (250169/1000000)⟩, ⟨358, true, (30621/200000)⟩, ⟨36, true, (166587/1000000)⟩, ⟨29, true, (8357/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨578, true, (8313/50000)⟩, ⟨357, true, (212211/1000000)⟩, ⟨148, true, (320581/1000000)⟩, ⟨45, true, (138119/500000)⟩, ⟨389, true, (250169/1000000)⟩, ⟨358, true, (30621/200000)⟩, ⟨36, true, (166587/1000000)⟩, ⟨29, true, (8357/62500)⟩, ⟨589, true, (351861/1000000)⟩, ⟨569, true, (38797/125000)⟩, ⟨138, true, (12119/40000)⟩, ⟨278, true, (419897/1000000)⟩, ⟨15, true, (406859/1000000)⟩, ⟨48, true, (383489/1000000)⟩, ⟨34, true, (43743/100000)⟩, ⟨135, true, (726927/1000000)⟩, ⟨249, true, (731629/1000000)⟩, ⟨367, true, (11129/100000)⟩, ⟨137, true, (377419/1000000)⟩, ⟨378, true, (173803/1000000)⟩, ⟨137, false, (52631/100000)⟩, ⟨78, true, (6856/15625)⟩, ⟨37, true, (91581/200000)⟩, ⟨146, false, (423483/1000000)⟩, ⟨347, false, (446167/1000000)⟩, ⟨456, false, (64843/200000)⟩, ⟨679, true, (108589/1000000)⟩, ⟨469, true, (92107/250000)⟩, ⟨279, false, (77293/200000)⟩, ⟨368, true, (4679/40000)⟩, ⟨247, true, (48219/125000)⟩, ⟨236, true, (31903/250000)⟩, ⟨156, true, (73709/200000)⟩, ⟨134, false, (718047/1000000)⟩, ⟨13, true, (405169/1000000)⟩, ⟨468, true, (197489/1000000)⟩, ⟨248, true, (25039/125000)⟩, ⟨489, true, (74947/200000)⟩, ⟨149, true, (292987/1000000)⟩, ⟨145, true, (281953/1000000)⟩, ⟨139, true, (179069/500000)⟩, ⟨125, true, (239237/500000)⟩, ⟨245, true, (350867/1000000)⟩, ⟨59, true, (376421/1000000)⟩, ⟨49, true, (8227/15625)⟩, ⟨24, true, (313283/1000000)⟩, ⟨123, true, (290807/1000000)⟩, ⟨456, true, (164867/1000000)⟩, ⟨379, true, (34753/250000)⟩, ⟨257, true, (66963/500000)⟩, ⟨56, true, (43861/200000)⟩, ⟨26, true, (127283/1000000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 59, 61, 62, 63, 64, 66, 69, 70, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 85, [34, 39, 12, 86, 59], ⟨14, true, (394477/1000000)⟩⟩, ⟨.polynomial 97, [35, 33, 13, 85, 60], ⟨16, true, (217559/1000000)⟩⟩, ⟨.polynomial 58, [36, 82, 14, 20, 61], ⟨17, true, (222297/1000000)⟩⟩, ⟨.polynomial 59, [92, 12, 91, 30, 28], ⟨269, true, (24339/125000)⟩⟩, ⟨.polynomial 10, [88, 13, 87, 36, 56], ⟨356, true, (49601/250000)⟩⟩, ⟨.polynomial 86, [35, 85, 54, 87, 67], ⟨457, true, (19367/200000)⟩⟩, ⟨.polynomial 98, [36, 83, 17, 87, 34], ⟨478, true, (193873/1000000)⟩⟩, ⟨.polynomial 87, [25, 88, 55, 89, 31], ⟨179, true, (21529/200000)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (21529/200000)⟩, ⟨478, true, (193873/1000000)⟩, ⟨457, true, (19367/200000)⟩, ⟨356, true, (49601/250000)⟩, ⟨269, true, (24339/125000)⟩, ⟨17, true, (222297/1000000)⟩, ⟨16, true, (217559/1000000)⟩, ⟨14, true, (394477/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 11, [15, 46, 101, 24, 79], ⟨129, true, (65707/500000)⟩⟩, ⟨.polynomial 60, [25, 35, 5, 90, 64], ⟨279, true, (40323/200000)⟩⟩, ⟨.polynomial 107, [94, 53, 93, 22, 50, 60, 83], ⟨169, true, (87987/500000)⟩⟩, ⟨.polynomial 62, [26, 62, 23, 42, 45, 99, 84], ⟨126, true, (105853/500000)⟩⟩, ⟨.polynomial 99, [57, 96, 101, 46, 107, 58, 45], ⟨26, true, (130717/1000000)⟩⟩, ⟨.polynomial 63, [16, 97, 60, 47, 108, 28, 46], ⟨56, true, (55739/250000)⟩⟩, ⟨.polynomial 64, [109, 54, 41, 48, 58, 98, 47], ⟨69, true, (322471/1000000)⟩⟩, ⟨.polynomial 65, [104, 25, 50, 61, 51, 99, 48], ⟨268, true, (145167/1000000)⟩⟩]
def state55 : List Endpoint := [⟨268, true, (145167/1000000)⟩, ⟨69, true, (322471/1000000)⟩, ⟨56, true, (55739/250000)⟩, ⟨26, true, (130717/1000000)⟩, ⟨126, true, (105853/500000)⟩, ⟨169, true, (87987/500000)⟩, ⟨279, true, (40323/200000)⟩, ⟨129, true, (65707/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [29, 99, 53, 22, 60, 45, 82], ⟨346, true, (183073/1000000)⟩⟩, ⟨.polynomial 114, [58, 112, 29, 106, 114, 64, 40], ⟨25, true, (230631/1000000)⟩⟩, ⟨.polynomial 115, [0, 100, 30, 48, 115, 12, 81], ⟨47, true, (24769/100000)⟩⟩, ⟨.polynomial 102, [64, 98, 35, 113, 26, 13, 90], ⟨257, true, (67489/500000)⟩⟩, ⟨.polynomial 108, [65, 12, 36, 17, 27, 102, 91], ⟨127, true, (3199/12500)⟩⟩, ⟨.polynomial 70, [108, 99, 60, 50, 36, 56, 54], ⟨568, true, (6599/25000)⟩⟩, ⟨.polynomial 71, [24, 105, 32, 49, 107, 11, 55], ⟨689, true, (27471/125000)⟩⟩, ⟨.polynomial 109, [113, 100, 61, 34, 14, 16, 87], ⟨178, true, (117181/500000)⟩⟩]
def state56 : List Endpoint := [⟨178, true, (117181/500000)⟩, ⟨689, true, (27471/125000)⟩, ⟨568, true, (6599/25000)⟩, ⟨127, true, (3199/12500)⟩, ⟨257, true, (67489/500000)⟩, ⟨47, true, (24769/100000)⟩, ⟨25, true, (230631/1000000)⟩, ⟨346, true, (183073/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 91, [38, 16, 23, 72, 58, 105, 57], ⟨79, true, (194423/1000000)⟩⟩, ⟨.polynomial 72, [40, 102, 35, 104, 30, 17, 79], ⟨379, true, (69609/500000)⟩⟩, ⟨.polynomial 110, [68, 3, 114, 63, 115, 34, 86], ⟨456, true, (167221/1000000)⟩⟩, ⟨.polynomial 103, [125, 102, 61], ⟨123, true, (18573/62500)⟩⟩, ⟨.polynomial 104, [15, 123, 117], ⟨24, true, (316717/1000000)⟩⟩, ⟨.polynomial 73, [35, 124, 12], ⟨34, true, (22133/50000)⟩⟩, ⟨.polynomial 74, [11, 5, 111], ⟨49, true, (535113/1000000)⟩⟩, ⟨.polynomial 25, [125, 28, 111], ⟨15, true, (408297/1000000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (408297/1000000)⟩, ⟨49, true, (535113/1000000)⟩, ⟨34, true, (22133/50000)⟩, ⟨24, true, (316717/1000000)⟩, ⟨123, true, (18573/62500)⟩, ⟨456, true, (167221/1000000)⟩, ⟨379, true, (69609/500000)⟩, ⟨79, true, (194423/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨15, true, (408297/1000000)⟩, ⟨49, true, (535113/1000000)⟩, ⟨34, true, (22133/50000)⟩, ⟨24, true, (316717/1000000)⟩, ⟨123, true, (18573/62500)⟩, ⟨456, true, (167221/1000000)⟩, ⟨379, true, (69609/500000)⟩, ⟨79, true, (194423/1000000)⟩, ⟨178, true, (117181/500000)⟩, ⟨689, true, (27471/125000)⟩, ⟨568, true, (6599/25000)⟩, ⟨127, true, (3199/12500)⟩, ⟨257, true, (67489/500000)⟩, ⟨346, true, (183073/1000000)⟩, ⟨268, true, (145167/1000000)⟩, ⟨69, true, (322471/1000000)⟩, ⟨56, true, (55739/250000)⟩, ⟨26, true, (130717/1000000)⟩, ⟨126, true, (105853/500000)⟩, ⟨169, true, (87987/500000)⟩, ⟨279, true, (40323/200000)⟩, ⟨129, true, (65707/500000)⟩, ⟨179, true, (21529/200000)⟩, ⟨478, true, (193873/1000000)⟩, ⟨457, true, (19367/200000)⟩, ⟨356, true, (49601/250000)⟩, ⟨17, true, (222297/1000000)⟩, ⟨16, true, (217559/1000000)⟩, ⟨14, true, (394477/1000000)⟩, ⟨578, true, (8313/50000)⟩, ⟨357, true, (212211/1000000)⟩, ⟨389, true, (250169/1000000)⟩, ⟨36, true, (166587/1000000)⟩, ⟨138, true, (12119/40000)⟩, ⟨48, true, (383489/1000000)⟩, ⟨135, true, (726927/1000000)⟩, ⟨249, true, (731629/1000000)⟩, ⟨367, true, (11129/100000)⟩, ⟨137, true, (377419/1000000)⟩, ⟨378, true, (173803/1000000)⟩, ⟨137, false, (52631/100000)⟩, ⟨78, true, (6856/15625)⟩, ⟨37, true, (91581/200000)⟩, ⟨368, true, (4679/40000)⟩, ⟨236, true, (31903/250000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 61, 63, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 75, [16, 85, 10], ⟨58, true, (144979/250000)⟩⟩, ⟨.polynomial 26, [88, 8, 73], ⟨59, true, (380423/1000000)⟩⟩, ⟨.polynomial 105, [29, 87, 73], ⟨18, true, (403559/1000000)⟩⟩, ⟨.polynomial 76, [88, 18, 12], ⟨89, true, (635239/1000000)⟩⟩, ⟨.polynomial 77, [48, 85, 29], ⟨235, true, (52377/125000)⟩⟩, ⟨.polynomial 78, [87, 86, 10], ⟨245, true, (353221/1000000)⟩⟩, ⟨.polynomial 111, [18, 17, 79], ⟨125, true, (241949/500000)⟩⟩, ⟨.polynomial 29, [84, 83, 26], ⟨139, true, (180987/500000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (180987/500000)⟩, ⟨125, true, (241949/500000)⟩, ⟨245, true, (353221/1000000)⟩, ⟨235, true, (52377/125000)⟩, ⟨89, true, (635239/1000000)⟩, ⟨18, true, (403559/1000000)⟩, ⟨59, true, (380423/1000000)⟩, ⟨58, true, (144979/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 92, [32, 83, 81], ⟨145, true, (56567/200000)⟩⟩, ⟨.polynomial 93, [84, 83, 31], ⟨149, true, (58729/200000)⟩⟩, ⟨.polynomial 31, [33, 84, 80], ⟨489, true, (379873/1000000)⟩⟩, ⟨.polynomial 80, [84, 40, 19], ⟨158, true, (246811/500000)⟩⟩, ⟨.polynomial 81, [46, 81], ⟨248, true, (100929/500000)⟩⟩, ⟨.polynomial 36, [2, 61], ⟨468, true, (200197/1000000)⟩⟩, ⟨.polynomial 38, [14], ⟨13, true, (408297/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (143433/200000)⟩⟩]
def state59 : List Endpoint := [⟨134, false, (143433/200000)⟩, ⟨13, true, (408297/1000000)⟩, ⟨468, true, (200197/1000000)⟩, ⟨248, true, (100929/500000)⟩, ⟨158, true, (246811/500000)⟩, ⟨489, true, (379873/1000000)⟩, ⟨149, true, (58729/200000)⟩, ⟨145, true, (56567/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [51], ⟨345, false, (273073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 30, 105, 49, 17, 52, 8], ⟨156, true, (370577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 31, 106, 50, 105, 48, 42], ⟨567, true, (109007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [86, 32, 107, 51, 45, 57, 94], ⟨167, true, (161427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [85, 96, 35, 52, 61, 59, 90], ⟨678, true, (33189/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 94, 47, 108, 38, 102, 39], ⟨267, true, (117507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 95, 48, 109, 24, 102, 101], ⟨347, true, (50397/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 96, 49, 110, 22, 11], ⟨578, true, (42049/250000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (42049/250000)⟩, ⟨347, true, (50397/200000)⟩, ⟨267, true, (117507/1000000)⟩, ⟨678, true, (33189/200000)⟩, ⟨167, true, (161427/1000000)⟩, ⟨567, true, (109007/1000000)⟩, ⟨156, true, (370577/1000000)⟩, ⟨345, false, (273073/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 34, 109, 40, 115, 19, 108], ⟨236, true, (127761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 97, 32, 112, 28, 19, 61], ⟨247, true, (388911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [83, 100, 46, 0, 83], ⟨279, false, (191653/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 98, 41, 45, 63, 17, 16], ⟨469, true, (371053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 99, 42, 46, 48, 50, 98], ⟨679, true, (21809/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [81, 11, 106, 54, 12, 79], ⟨456, false, (323611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [82, 103, 68, 60, 15, 30], ⟨17, true, (111633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [83, 104, 69, 61, 14, 15], ⟨347, false, (88961/200000)⟩⟩]
def state61 : List Endpoint := [⟨347, false, (88961/200000)⟩, ⟨17, true, (111633/500000)⟩, ⟨456, false, (323611/1000000)⟩, ⟨679, true, (21809/200000)⟩, ⟨469, true, (371053/1000000)⟩, ⟨279, false, (191653/500000)⟩, ⟨247, true, (388911/1000000)⟩, ⟨236, true, (127761/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [72, 12, 69, 109, 17, 74], ⟨36, true, (10453/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [73, 13, 70, 110, 17, 108], ⟨146, false, (422361/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 107, 109, 58, 36, 123, 19], ⟨37, true, (461099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [84, 57, 109, 110, 69, 32, 31], ⟨78, true, (110891/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [85, 58, 110, 111, 20, 87], ⟨137, false, (262909/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [86, 59, 111, 112, 115, 70, 68], ⟨378, true, (174143/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 108, 110, 14, 73, 71, 30], ⟨137, true, (189337/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 109, 111, 15, 64, 82, 115], ⟨367, true, (3483/31250)⟩⟩]
def state62 : List Endpoint := [⟨367, true, (3483/31250)⟩, ⟨137, true, (189337/500000)⟩, ⟨378, true, (174143/1000000)⟩, ⟨137, false, (262909/500000)⟩, ⟨78, true, (110891/250000)⟩, ⟨37, true, (461099/1000000)⟩, ⟨146, false, (422361/1000000)⟩, ⟨36, true, (10453/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨367, true, (3483/31250)⟩, ⟨137, true, (189337/500000)⟩, ⟨378, true, (174143/1000000)⟩, ⟨137, false, (262909/500000)⟩, ⟨78, true, (110891/250000)⟩, ⟨37, true, (461099/1000000)⟩, ⟨146, false, (422361/1000000)⟩, ⟨36, true, (10453/62500)⟩, ⟨347, false, (88961/200000)⟩, ⟨17, true, (111633/500000)⟩, ⟨456, false, (323611/1000000)⟩, ⟨679, true, (21809/200000)⟩, ⟨469, true, (371053/1000000)⟩, ⟨279, false, (191653/500000)⟩, ⟨247, true, (388911/1000000)⟩, ⟨236, true, (127761/1000000)⟩, ⟨578, true, (42049/250000)⟩, ⟨347, true, (50397/200000)⟩, ⟨267, true, (117507/1000000)⟩, ⟨678, true, (33189/200000)⟩, ⟨567, true, (109007/1000000)⟩, ⟨156, true, (370577/1000000)⟩, ⟨134, false, (143433/200000)⟩, ⟨13, true, (408297/1000000)⟩, ⟨468, true, (200197/1000000)⟩, ⟨248, true, (100929/500000)⟩, ⟨489, true, (379873/1000000)⟩, ⟨149, true, (58729/200000)⟩, ⟨145, true, (56567/200000)⟩, ⟨139, true, (180987/500000)⟩, ⟨125, true, (241949/500000)⟩, ⟨245, true, (353221/1000000)⟩, ⟨59, true, (380423/1000000)⟩, ⟨58, true, (144979/250000)⟩, ⟨49, true, (535113/1000000)⟩, ⟨24, true, (316717/1000000)⟩, ⟨123, true, (18573/62500)⟩, ⟨456, true, (167221/1000000)⟩, ⟨379, true, (69609/500000)⟩, ⟨178, true, (117181/500000)⟩, ⟨257, true, (67489/500000)⟩, ⟨346, true, (183073/1000000)⟩, ⟨268, true, (145167/1000000)⟩, ⟨56, true, (55739/250000)⟩, ⟨26, true, (130717/1000000)⟩, ⟨129, true, (65707/500000)⟩, ⟨14, true, (394477/1000000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 38, 39, 41, 43, 44, 45, 46, 48, 52, 53, 54, 56, 57, 61, 68, 73, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 41, [18, 11], ⟨249, true, (366701/500000)⟩⟩, ⟨.polynomial 42, [1, 21], ⟨135, true, (727313/1000000)⟩⟩, ⟨.polynomial 0, [9, 94, 43], ⟨34, true, (443321/1000000)⟩⟩, ⟨.polynomial 44, [95, 92, 27], ⟨48, true, (386197/1000000)⟩⟩, ⟨.polynomial 45, [95, 13, 81], ⟨15, true, (204633/500000)⟩⟩, ⟨.polynomial 94, [23, 47, 24], ⟨278, true, (428619/1000000)⟩⟩, ⟨.polynomial 2, [23, 44, 84], ⟨349, true, (484203/1000000)⟩⟩, ⟨.polynomial 112, [84, 23, 46], ⟨158, true, (247779/500000)⟩⟩]
def state63 : List Endpoint := [⟨158, true, (247779/500000)⟩, ⟨349, true, (484203/1000000)⟩, ⟨278, true, (428619/1000000)⟩, ⟨15, true, (204633/500000)⟩, ⟨48, true, (386197/1000000)⟩, ⟨34, true, (443321/1000000)⟩, ⟨135, true, (727313/1000000)⟩, ⟨249, true, (366701/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 53, [28, 84, 19], ⟨569, true, (77763/250000)⟩⟩, ⟨.polynomial 106, [25, 85, 83], ⟨589, true, (88549/250000)⟩⟩, ⟨.polynomial 4, [45, 55, 104, 9, 72], ⟨29, true, (67421/500000)⟩⟩, ⟨.polynomial 95, [34, 11, 16, 92, 14], ⟨36, true, (84049/500000)⟩⟩, ⟨.polynomial 5, [96, 59, 94, 10, 34], ⟨358, true, (2396/15625)⟩⟩, ⟨.polynomial 6, [95, 42, 6, 60, 35], ⟨389, true, (251497/1000000)⟩⟩, ⟨.polynomial 113, [49, 42, 60, 45, 76], ⟨45, true, (8783/31250)⟩⟩, ⟨.polynomial 57, [102, 41, 40, 42, 76], ⟨148, true, (81181/250000)⟩⟩]
def state64 : List Endpoint := [⟨148, true, (81181/250000)⟩, ⟨45, true, (8783/31250)⟩, ⟨389, true, (251497/1000000)⟩, ⟨358, true, (2396/15625)⟩, ⟨36, true, (84049/500000)⟩, ⟨29, true, (67421/500000)⟩, ⟨589, true, (88549/250000)⟩, ⟨569, true, (77763/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 8, [109, 93, 107, 14, 83], ⟨357, true, (13267/62500)⟩⟩, ⟨.polynomial 9, [108, 9, 50, 94, 84], ⟨578, true, (168499/1000000)⟩⟩, ⟨.polynomial 85, [41, 46, 13, 101, 74], ⟨14, true, (397469/1000000)⟩⟩, ⟨.polynomial 97, [42, 40, 14, 100, 75], ⟨16, true, (220123/1000000)⟩⟩, ⟨.polynomial 58, [43, 97, 15, 21, 76], ⟨17, true, (7009/31250)⟩⟩, ⟨.polynomial 59, [107, 12, 106, 33, 31], ⟨269, true, (24503/125000)⟩⟩, ⟨.polynomial 10, [103, 13, 102, 43, 71], ⟨356, true, (49799/250000)⟩⟩, ⟨.polynomial 86, [37, 100, 63, 102, 82], ⟨457, true, (97619/1000000)⟩⟩]
def state65 : List Endpoint := [⟨457, true, (97619/1000000)⟩, ⟨356, true, (49799/250000)⟩, ⟨269, true, (24503/125000)⟩, ⟨17, true, (7009/31250)⟩, ⟨16, true, (220123/1000000)⟩, ⟨14, true, (397469/1000000)⟩, ⟨578, true, (168499/1000000)⟩, ⟨357, true, (13267/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 98, [38, 98, 18, 102, 37], ⟨478, true, (99177/500000)⟩⟩, ⟨.polynomial 87, [26, 103, 63, 104, 33], ⟨179, true, (108281/1000000)⟩⟩, ⟨.polynomial 11, [15, 53, 116, 25, 94], ⟨129, true, (132131/1000000)⟩⟩, ⟨.polynomial 60, [26, 38, 5, 105, 79], ⟨279, true, (50739/250000)⟩⟩, ⟨.polynomial 107, [109, 60, 108, 23, 57, 71, 98], ⟨169, true, (179181/1000000)⟩⟩, ⟨.polynomial 62, [27, 73, 24, 44, 52, 114, 99], ⟨126, true, (215433/1000000)⟩⟩, ⟨.polynomial 99, [65, 111, 116, 53, 122, 66, 52], ⟨26, true, (132553/1000000)⟩⟩, ⟨.polynomial 63, [16, 112, 68, 54, 123, 29, 53], ⟨56, true, (56491/250000)⟩⟩]
def state66 : List Endpoint := [⟨56, true, (56491/250000)⟩, ⟨26, true, (132553/1000000)⟩, ⟨126, true, (215433/1000000)⟩, ⟨169, true, (179181/1000000)⟩, ⟨279, true, (50739/250000)⟩, ⟨129, true, (132131/1000000)⟩, ⟨179, true, (108281/1000000)⟩, ⟨478, true, (99177/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [124, 61, 44, 55, 66, 113, 54], ⟨69, true, (16379/50000)⟩⟩, ⟨.polynomial 65, [119, 80, 57, 69, 58, 114, 55], ⟨268, true, (148419/1000000)⟩⟩, ⟨.polynomial 100, [30, 114, 60, 22, 68, 82, 97], ⟨346, true, (186153/1000000)⟩⟩, ⟨.polynomial 114, [65, 127, 30, 121, 129, 72, 41], ⟨25, true, (233487/1000000)⟩⟩, ⟨.polynomial 115, [0, 115, 31, 50, 130, 12, 96], ⟨47, true, (251073/1000000)⟩⟩, ⟨.polynomial 102, [72, 113, 36, 128, 26, 13, 105], ⟨257, true, (27167/200000)⟩⟩, ⟨.polynomial 108, [73, 12, 37, 17, 27, 117, 106], ⟨127, true, (259021/1000000)⟩⟩, ⟨.polynomial 70, [123, 114, 67, 87, 37, 63, 61], ⟨568, true, (267281/1000000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (267281/1000000)⟩, ⟨127, true, (259021/1000000)⟩, ⟨257, true, (27167/200000)⟩, ⟨47, true, (251073/1000000)⟩, ⟨25, true, (233487/1000000)⟩, ⟨346, true, (186153/1000000)⟩, ⟨268, true, (148419/1000000)⟩, ⟨69, true, (16379/50000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨568, true, (267281/1000000)⟩, ⟨127, true, (259021/1000000)⟩, ⟨257, true, (27167/200000)⟩, ⟨47, true, (251073/1000000)⟩, ⟨346, true, (186153/1000000)⟩, ⟨268, true, (148419/1000000)⟩, ⟨69, true, (16379/50000)⟩, ⟨56, true, (56491/250000)⟩, ⟨26, true, (132553/1000000)⟩, ⟨126, true, (215433/1000000)⟩, ⟨169, true, (179181/1000000)⟩, ⟨279, true, (50739/250000)⟩, ⟨129, true, (132131/1000000)⟩, ⟨179, true, (108281/1000000)⟩, ⟨478, true, (99177/500000)⟩, ⟨457, true, (97619/1000000)⟩, ⟨356, true, (49799/250000)⟩, ⟨17, true, (7009/31250)⟩, ⟨16, true, (220123/1000000)⟩, ⟨14, true, (397469/1000000)⟩, ⟨578, true, (168499/1000000)⟩, ⟨357, true, (13267/62500)⟩, ⟨148, true, (81181/250000)⟩, ⟨389, true, (251497/1000000)⟩, ⟨358, true, (2396/15625)⟩, ⟨36, true, (84049/500000)⟩, ⟨589, true, (88549/250000)⟩, ⟨278, true, (428619/1000000)⟩, ⟨48, true, (386197/1000000)⟩, ⟨34, true, (443321/1000000)⟩, ⟨135, true, (727313/1000000)⟩, ⟨249, true, (366701/500000)⟩, ⟨367, true, (3483/31250)⟩, ⟨137, true, (189337/500000)⟩, ⟨378, true, (174143/1000000)⟩, ⟨137, false, (262909/500000)⟩, ⟨78, true, (110891/250000)⟩, ⟨37, true, (461099/1000000)⟩, ⟨469, true, (371053/1000000)⟩, ⟨236, true, (127761/1000000)⟩, ⟨134, false, (143433/200000)⟩, ⟨13, true, (408297/1000000)⟩, ⟨489, true, (379873/1000000)⟩, ⟨149, true, (58729/200000)⟩, ⟨245, true, (353221/1000000)⟩, ⟨379, true, (69609/500000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 52, 55, 62, 63, 66, 67, 71, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [22, 79, 46, 38, 81, 10, 40], ⟨689, true, (2221/10000)⟩⟩, ⟨.polynomial 109, [87, 74, 44, 28, 13, 15, 61], ⟨178, true, (119243/500000)⟩⟩, ⟨.polynomial 91, [31, 15, 21, 47, 43, 79, 42], ⟨79, true, (197039/1000000)⟩⟩, ⟨.polynomial 72, [33, 76, 49, 78, 27, 16, 53], ⟨379, true, (27883/200000)⟩⟩, ⟨.polynomial 110, [48, 3, 88, 46, 89, 30, 60], ⟨456, true, (84787/500000)⟩⟩, ⟨.polynomial 103, [99, 76, 46], ⟨123, true, (37537/125000)⟩⟩, ⟨.polynomial 104, [14, 97, 91], ⟨24, true, (318553/1000000)⟩⟩, ⟨.polynomial 73, [32, 98, 11], ⟨34, true, (447251/1000000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (447251/1000000)⟩, ⟨24, true, (318553/1000000)⟩, ⟨123, true, (37537/125000)⟩, ⟨456, true, (84787/500000)⟩, ⟨379, true, (27883/200000)⟩, ⟨79, true, (197039/1000000)⟩, ⟨178, true, (119243/500000)⟩, ⟨689, true, (2221/10000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 74, [11, 5, 85], ⟨49, true, (67639/125000)⟩⟩, ⟨.polynomial 25, [99, 26, 85], ⟨15, true, (25643/62500)⟩⟩, ⟨.polynomial 75, [17, 98, 10], ⟨58, true, (117249/200000)⟩⟩, ⟨.polynomial 26, [101, 8, 86], ⟨59, true, (383039/1000000)⟩⟩, ⟨.polynomial 105, [30, 100, 86], ⟨18, true, (406123/1000000)⟩⟩, ⟨.polynomial 76, [101, 19, 12], ⟨89, true, (16067/25000)⟩⟩, ⟨.polynomial 77, [53, 98, 30], ⟨235, true, (419957/1000000)⟩⟩, ⟨.polynomial 78, [100, 99, 10], ⟨245, true, (177787/500000)⟩⟩]
def state69 : List Endpoint := [⟨245, true, (177787/500000)⟩, ⟨235, true, (419957/1000000)⟩, ⟨89, true, (16067/25000)⟩, ⟨18, true, (406123/1000000)⟩, ⟨59, true, (383039/1000000)⟩, ⟨58, true, (117249/200000)⟩, ⟨15, true, (25643/62500)⟩, ⟨49, true, (67639/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 111, [18, 17, 92], ⟨125, true, (30491/62500)⟩⟩, ⟨.polynomial 29, [97, 96, 27], ⟨139, true, (365181/1000000)⟩⟩, ⟨.polynomial 92, [33, 96, 94], ⟨145, true, (283619/1000000)⟩⟩, ⟨.polynomial 93, [97, 96, 32], ⟨149, true, (294281/1000000)⟩⟩, ⟨.polynomial 31, [34, 97, 93], ⟨489, true, (192177/500000)⟩⟩, ⟨.polynomial 80, [97, 41, 19], ⟨158, true, (99997/200000)⟩⟩, ⟨.polynomial 81, [50, 94], ⟨248, true, (203283/1000000)⟩⟩, ⟨.polynomial 36, [2, 74], ⟨468, true, (101279/500000)⟩⟩]
def state70 : List Endpoint := [⟨468, true, (101279/500000)⟩, ⟨248, true, (203283/1000000)⟩, ⟨158, true, (99997/200000)⟩, ⟨489, true, (192177/500000)⟩, ⟨149, true, (294281/1000000)⟩, ⟨145, true, (283619/1000000)⟩, ⟨139, true, (365181/1000000)⟩, ⟨125, true, (30491/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 38, [14], ⟨13, true, (25643/62500)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (716381/1000000)⟩⟩, ⟨.polynomial 82, [56], ⟨345, false, (272687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [97, 31, 118, 52, 17, 57, 8], ⟨156, true, (23259/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [98, 32, 119, 53, 118, 49, 43], ⟨567, true, (109203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [99, 33, 120, 54, 46, 62, 107], ⟨167, true, (40659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [98, 109, 36, 55, 66, 64, 103], ⟨678, true, (167159/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [97, 107, 48, 121, 39, 115, 40], ⟨267, true, (118379/1000000)⟩⟩]
def state71 : List Endpoint := [⟨267, true, (118379/1000000)⟩, ⟨678, true, (167159/1000000)⟩, ⟨167, true, (40659/250000)⟩, ⟨567, true, (109203/1000000)⟩, ⟨156, true, (23259/62500)⟩, ⟨345, false, (272687/1000000)⟩, ⟨134, false, (716381/1000000)⟩, ⟨13, true, (25643/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [98, 108, 49, 122, 24, 115, 114], ⟨347, true, (7897/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [99, 109, 50, 123, 22, 11], ⟨578, true, (21273/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [98, 34, 122, 41, 128, 19, 121], ⟨236, true, (127861/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [98, 110, 32, 125, 28, 19, 66], ⟨247, true, (7821/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [96, 113, 47, 0, 96], ⟨279, false, (381167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [94, 111, 42, 46, 68, 17, 16], ⟨469, true, (373337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [95, 112, 43, 47, 49, 51, 111], ⟨679, true, (21879/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [94, 11, 119, 55, 12, 92], ⟨456, false, (40391/125000)⟩⟩]
def state72 : List Endpoint := [⟨456, false, (40391/125000)⟩, ⟨679, true, (21879/200000)⟩, ⟨469, true, (373337/1000000)⟩, ⟨279, false, (381167/1000000)⟩, ⟨247, true, (7821/20000)⟩, ⟨236, true, (127861/1000000)⟩, ⟨578, true, (21273/125000)⟩, ⟨347, true, (7897/31250)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨456, false, (40391/125000)⟩, ⟨679, true, (21879/200000)⟩, ⟨469, true, (373337/1000000)⟩, ⟨279, false, (381167/1000000)⟩, ⟨247, true, (7821/20000)⟩, ⟨236, true, (127861/1000000)⟩, ⟨578, true, (21273/125000)⟩, ⟨347, true, (7897/31250)⟩, ⟨267, true, (118379/1000000)⟩, ⟨678, true, (167159/1000000)⟩, ⟨167, true, (40659/250000)⟩, ⟨567, true, (109203/1000000)⟩, ⟨156, true, (23259/62500)⟩, ⟨345, false, (272687/1000000)⟩, ⟨134, false, (716381/1000000)⟩, ⟨13, true, (25643/62500)⟩, ⟨468, true, (101279/500000)⟩, ⟨248, true, (203283/1000000)⟩, ⟨489, true, (192177/500000)⟩, ⟨149, true, (294281/1000000)⟩, ⟨145, true, (283619/1000000)⟩, ⟨139, true, (365181/1000000)⟩, ⟨125, true, (30491/62500)⟩, ⟨245, true, (177787/500000)⟩, ⟨89, true, (16067/25000)⟩, ⟨18, true, (406123/1000000)⟩, ⟨59, true, (383039/1000000)⟩, ⟨15, true, (25643/62500)⟩, ⟨49, true, (67639/125000)⟩, ⟨34, true, (447251/1000000)⟩, ⟨24, true, (318553/1000000)⟩, ⟨123, true, (37537/125000)⟩, ⟨456, true, (84787/500000)⟩, ⟨379, true, (27883/200000)⟩, ⟨689, true, (2221/10000)⟩, ⟨257, true, (27167/200000)⟩, ⟨346, true, (186153/1000000)⟩, ⟨268, true, (148419/1000000)⟩, ⟨56, true, (56491/250000)⟩, ⟨26, true, (132553/1000000)⟩, ⟨129, true, (132131/1000000)⟩, ⟨179, true, (108281/1000000)⟩, ⟨457, true, (97619/1000000)⟩, ⟨356, true, (49799/250000)⟩, ⟨14, true, (397469/1000000)⟩, ⟨357, true, (13267/62500)⟩, ⟨389, true, (251497/1000000)⟩, ⟨48, true, (386197/1000000)⟩, ⟨135, true, (727313/1000000)⟩, ⟨367, true, (3483/31250)⟩, ⟨137, true, (189337/500000)⟩, ⟨137, false, (262909/500000)⟩, ⟨37, true, (461099/1000000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 39, 42, 44, 45, 47, 48, 52, 53, 55, 56, 59, 61, 63, 68, 70, 72, 73, 75, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [62, 83, 50, 45, 15, 27], ⟨17, true, (224953/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [63, 84, 51, 46, 14, 15], ⟨347, false, (443633/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [53, 12, 51, 89, 17, 54], ⟨36, true, (4213/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [54, 13, 52, 90, 17, 88], ⟨146, false, (421379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 87, 89, 46, 33, 103, 19], ⟨37, true, (463217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 46, 89, 90, 52, 30, 29], ⟨78, true, (223643/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [65, 47, 90, 91, 20, 67], ⟨137, false, (26269/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [66, 48, 91, 92, 95, 60, 53], ⟨378, true, (43609/250000)⟩⟩]
def state73 : List Endpoint := [⟨378, true, (43609/250000)⟩, ⟨137, false, (26269/50000)⟩, ⟨78, true, (223643/500000)⟩, ⟨37, true, (463217/1000000)⟩, ⟨146, false, (421379/1000000)⟩, ⟨36, true, (4213/25000)⟩, ⟨347, false, (443633/1000000)⟩, ⟨17, true, (224953/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 88, 90, 14, 56, 61, 29], ⟨137, true, (189873/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 89, 91, 15, 52, 63, 95], ⟨367, true, (111569/1000000)⟩⟩, ⟨.polynomial 41, [18, 11], ⟨249, true, (22957/31250)⟩⟩, ⟨.polynomial 42, [1, 22], ⟨135, true, (363811/500000)⟩⟩, ⟨.polynomial 0, [9, 110, 48], ⟨34, true, (447673/1000000)⟩⟩, ⟨.polynomial 44, [111, 108, 29], ⟨48, true, (194279/500000)⟩⟩, ⟨.polynomial 45, [111, 13, 97], ⟨15, true, (410953/1000000)⟩⟩, ⟨.polynomial 94, [23, 52, 24], ⟨278, true, (433957/1000000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (433957/1000000)⟩, ⟨15, true, (410953/1000000)⟩, ⟨48, true, (194279/500000)⟩, ⟨34, true, (447673/1000000)⟩, ⟨135, true, (363811/500000)⟩, ⟨249, true, (22957/31250)⟩, ⟨367, true, (111569/1000000)⟩, ⟨137, true, (189873/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 2, [23, 49, 100], ⟨349, true, (485119/1000000)⟩⟩, ⟨.polynomial 53, [28, 99, 18], ⟨569, true, (155799/500000)⟩⟩, ⟨.polynomial 106, [24, 100, 98], ⟨589, true, (44523/125000)⟩⟩, ⟨.polynomial 4, [49, 59, 119, 8, 87], ⟨29, true, (135559/1000000)⟩⟩, ⟨.polynomial 95, [35, 10, 15, 107, 13], ⟨36, true, (42281/250000)⟩⟩, ⟨.polynomial 5, [111, 74, 109, 9, 35], ⟨358, true, (153551/1000000)⟩⟩, ⟨.polynomial 6, [110, 43, 5, 75, 36], ⟨389, true, (7893/31250)⟩⟩, ⟨.polynomial 113, [53, 43, 67, 46, 91], ⟨45, true, (142223/500000)⟩⟩]
def state75 : List Endpoint := [⟨45, true, (142223/500000)⟩, ⟨389, true, (7893/31250)⟩, ⟨358, true, (153551/1000000)⟩, ⟨36, true, (42281/250000)⟩, ⟨29, true, (135559/1000000)⟩, ⟨589, true, (44523/125000)⟩, ⟨569, true, (155799/500000)⟩, ⟨349, true, (485119/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 57, [117, 42, 41, 43, 91], ⟨148, true, (328379/1000000)⟩⟩, ⟨.polynomial 8, [124, 108, 122, 13, 98], ⟨357, true, (1327/6250)⟩⟩, ⟨.polynomial 85, [41, 46, 11, 115, 88], ⟨14, true, (199791/500000)⟩⟩, ⟨.polynomial 97, [42, 39, 12, 114, 89], ⟨16, true, (221911/1000000)⟩⟩, ⟨.polynomial 58, [43, 111, 13, 19, 90], ⟨17, true, (112879/500000)⟩⟩, ⟨.polynomial 59, [121, 11, 120, 31, 29], ⟨269, true, (49283/250000)⟩⟩, ⟨.polynomial 10, [117, 12, 116, 42, 85], ⟨356, true, (199813/1000000)⟩⟩, ⟨.polynomial 86, [35, 114, 66, 116, 96], ⟨457, true, (49089/500000)⟩⟩]
def state76 : List Endpoint := [⟨457, true, (49089/500000)⟩, ⟨356, true, (199813/1000000)⟩, ⟨269, true, (49283/250000)⟩, ⟨17, true, (112879/500000)⟩, ⟨16, true, (221911/1000000)⟩, ⟨14, true, (199791/500000)⟩, ⟨357, true, (1327/6250)⟩, ⟨148, true, (328379/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨457, true, (49089/500000)⟩, ⟨356, true, (199813/1000000)⟩, ⟨269, true, (49283/250000)⟩, ⟨17, true, (112879/500000)⟩, ⟨16, true, (221911/1000000)⟩, ⟨14, true, (199791/500000)⟩, ⟨357, true, (1327/6250)⟩, ⟨148, true, (328379/1000000)⟩, ⟨45, true, (142223/500000)⟩, ⟨389, true, (7893/31250)⟩, ⟨358, true, (153551/1000000)⟩, ⟨36, true, (42281/250000)⟩, ⟨29, true, (135559/1000000)⟩, ⟨589, true, (44523/125000)⟩, ⟨278, true, (433957/1000000)⟩, ⟨15, true, (410953/1000000)⟩, ⟨48, true, (194279/500000)⟩, ⟨34, true, (447673/1000000)⟩, ⟨135, true, (363811/500000)⟩, ⟨249, true, (22957/31250)⟩, ⟨367, true, (111569/1000000)⟩, ⟨137, true, (189873/500000)⟩, ⟨378, true, (43609/250000)⟩, ⟨137, false, (26269/50000)⟩, ⟨78, true, (223643/500000)⟩, ⟨37, true, (463217/1000000)⟩, ⟨146, false, (421379/1000000)⟩, ⟨347, false, (443633/1000000)⟩, ⟨679, true, (21879/200000)⟩, ⟨469, true, (373337/1000000)⟩, ⟨279, false, (381167/1000000)⟩, ⟨247, true, (7821/20000)⟩, ⟨236, true, (127861/1000000)⟩, ⟨567, true, (109203/1000000)⟩, ⟨134, false, (716381/1000000)⟩, ⟨13, true, (25643/62500)⟩, ⟨468, true, (101279/500000)⟩, ⟨248, true, (203283/1000000)⟩, ⟨489, true, (192177/500000)⟩, ⟨149, true, (294281/1000000)⟩, ⟨145, true, (283619/1000000)⟩, ⟨139, true, (365181/1000000)⟩, ⟨125, true, (30491/62500)⟩, ⟨245, true, (177787/500000)⟩, ⟨59, true, (383039/1000000)⟩, ⟨49, true, (67639/125000)⟩, ⟨24, true, (318553/1000000)⟩, ⟨123, true, (37537/125000)⟩, ⟨456, true, (84787/500000)⟩, ⟨379, true, (27883/200000)⟩, ⟨689, true, (2221/10000)⟩, ⟨56, true, (56491/250000)⟩, ⟨26, true, (132553/1000000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 36, 37, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 60, 62, 63, 64, 65, 66, 70, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 98, [31, 80, 14, 84, 30], ⟨478, true, (201291/1000000)⟩⟩, ⟨.polynomial 87, [22, 85, 50, 86, 28], ⟨179, true, (108833/1000000)⟩⟩, ⟨.polynomial 11, [14, 41, 98, 21, 76], ⟨129, true, (66317/500000)⟩⟩, ⟨.polynomial 60, [22, 31, 5, 87, 61], ⟨279, true, (8159/40000)⟩⟩, ⟨.polynomial 107, [91, 48, 90, 19, 45, 55, 80], ⟨169, true, (90877/500000)⟩⟩, ⟨.polynomial 62, [23, 57, 20, 37, 40, 96, 81], ⟨126, true, (108773/500000)⟩⟩, ⟨.polynomial 99, [52, 93, 98, 41, 104, 53, 40], ⟨26, true, (133601/1000000)⟩⟩, ⟨.polynomial 63, [15, 94, 55, 42, 105, 25, 41], ⟨56, true, (28563/125000)⟩⟩]
def state77 : List Endpoint := [⟨56, true, (28563/125000)⟩, ⟨26, true, (133601/1000000)⟩, ⟨126, true, (108773/500000)⟩, ⟨169, true, (90877/500000)⟩, ⟨279, true, (8159/40000)⟩, ⟨129, true, (66317/500000)⟩, ⟨179, true, (108833/1000000)⟩, ⟨478, true, (201291/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 64, [106, 49, 37, 43, 53, 95, 42], ⟨69, true, (20717/62500)⟩⟩, ⟨.polynomial 65, [101, 62, 45, 56, 46, 96, 43], ⟨268, true, (150631/1000000)⟩⟩, ⟨.polynomial 100, [26, 96, 48, 21, 55, 64, 79], ⟨346, true, (7541/40000)⟩⟩, ⟨.polynomial 114, [53, 109, 26, 103, 111, 59, 37], ⟨25, true, (58949/250000)⟩⟩, ⟨.polynomial 115, [0, 97, 27, 43, 112, 12, 78], ⟨47, true, (50691/200000)⟩⟩, ⟨.polynomial 102, [59, 95, 32, 110, 25, 13, 87], ⟨257, true, (68181/500000)⟩⟩, ⟨.polynomial 90, [50, 96, 64, 14, 52, 47, 72], ⟨578, true, (8537/50000)⟩⟩, ⟨.polynomial 108, [61, 13, 34, 18, 27, 100, 89], ⟨127, true, (130611/500000)⟩⟩]
def state78 : List Endpoint := [⟨127, true, (130611/500000)⟩, ⟨578, true, (8537/50000)⟩, ⟨257, true, (68181/500000)⟩, ⟨47, true, (50691/200000)⟩, ⟨25, true, (58949/250000)⟩, ⟨346, true, (7541/40000)⟩, ⟨268, true, (150631/1000000)⟩, ⟨69, true, (20717/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 70, [106, 97, 56, 70, 34, 52, 50], ⟨568, true, (135093/500000)⟩⟩, ⟨.polynomial 71, [24, 103, 70, 46, 105, 12, 51], ⟨689, true, (112059/500000)⟩⟩, ⟨.polynomial 109, [111, 98, 57, 32, 15, 17, 85], ⟨178, true, (120591/500000)⟩⟩, ⟨.polynomial 91, [36, 17, 24, 68, 54, 103, 53], ⟨79, true, (49759/250000)⟩⟩, ⟨.polynomial 72, [38, 100, 73, 102, 30, 18, 77], ⟨379, true, (2181/15625)⟩⟩, ⟨.polynomial 110, [64, 3, 112, 59, 113, 34, 84], ⟨456, true, (171703/1000000)⟩⟩, ⟨.polynomial 103, [123, 100, 57], ⟨123, true, (302287/1000000)⟩⟩, ⟨.polynomial 104, [16, 121, 115], ⟨24, true, (319601/1000000)⟩⟩]
def state79 : List Endpoint := [⟨24, true, (319601/1000000)⟩, ⟨123, true, (302287/1000000)⟩, ⟨456, true, (171703/1000000)⟩, ⟨379, true, (2181/15625)⟩, ⟨79, true, (49759/250000)⟩, ⟨178, true, (120591/500000)⟩, ⟨689, true, (112059/500000)⟩, ⟨568, true, (135093/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨24, true, (319601/1000000)⟩, ⟨123, true, (302287/1000000)⟩, ⟨456, true, (171703/1000000)⟩, ⟨379, true, (2181/15625)⟩, ⟨79, true, (49759/250000)⟩, ⟨178, true, (120591/500000)⟩, ⟨689, true, (112059/500000)⟩, ⟨568, true, (135093/500000)⟩, ⟨127, true, (130611/500000)⟩, ⟨578, true, (8537/50000)⟩, ⟨257, true, (68181/500000)⟩, ⟨47, true, (50691/200000)⟩, ⟨346, true, (7541/40000)⟩, ⟨268, true, (150631/1000000)⟩, ⟨69, true, (20717/62500)⟩, ⟨56, true, (28563/125000)⟩, ⟨26, true, (133601/1000000)⟩, ⟨126, true, (108773/500000)⟩, ⟨169, true, (90877/500000)⟩, ⟨279, true, (8159/40000)⟩, ⟨129, true, (66317/500000)⟩, ⟨179, true, (108833/1000000)⟩, ⟨478, true, (201291/1000000)⟩, ⟨457, true, (49089/500000)⟩, ⟨356, true, (199813/1000000)⟩, ⟨17, true, (112879/500000)⟩, ⟨16, true, (221911/1000000)⟩, ⟨14, true, (199791/500000)⟩, ⟨357, true, (1327/6250)⟩, ⟨389, true, (7893/31250)⟩, ⟨36, true, (42281/250000)⟩, ⟨48, true, (194279/500000)⟩, ⟨135, true, (363811/500000)⟩, ⟨249, true, (22957/31250)⟩, ⟨367, true, (111569/1000000)⟩, ⟨137, true, (189873/500000)⟩, ⟨378, true, (43609/250000)⟩, ⟨137, false, (26269/50000)⟩, ⟨78, true, (223643/500000)⟩, ⟨37, true, (463217/1000000)⟩, ⟨236, true, (127861/1000000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨58, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 35, 40, 42, 43, 44, 45, 46, 47, 48, 49, 56, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 73, [30, 86, 12], ⟨34, true, (450649/1000000)⟩⟩, ⟨.polynomial 74, [12, 5, 73], ⟨49, true, (545491/1000000)⟩⟩, ⟨.polynomial 25, [87, 27, 73], ⟨15, true, (205879/500000)⟩⟩, ⟨.polynomial 75, [18, 86, 10], ⟨58, true, (59169/100000)⟩⟩, ⟨.polynomial 26, [89, 8, 74], ⟨59, true, (96259/250000)⟩⟩, ⟨.polynomial 105, [31, 88, 74], ⟨18, true, (407911/1000000)⟩⟩, ⟨.polynomial 76, [89, 20, 12], ⟨89, true, (64859/100000)⟩⟩, ⟨.polynomial 77, [47, 86, 31], ⟨235, true, (210337/500000)⟩⟩]
def state80 : List Endpoint := [⟨235, true, (210337/500000)⟩, ⟨89, true, (64859/100000)⟩, ⟨18, true, (407911/1000000)⟩, ⟨59, true, (96259/250000)⟩, ⟨58, true, (59169/100000)⟩, ⟨15, true, (205879/500000)⟩, ⟨49, true, (545491/1000000)⟩, ⟨34, true, (450649/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 78, [88, 87, 10], ⟨245, true, (357703/1000000)⟩⟩, ⟨.polynomial 111, [19, 17, 80], ⟨125, true, (61323/125000)⟩⟩, ⟨.polynomial 29, [85, 84, 28], ⟨139, true, (183877/500000)⟩⟩, ⟨.polynomial 92, [34, 84, 82], ⟨145, true, (142089/500000)⟩⟩, ⟨.polynomial 93, [85, 84, 33], ⟨149, true, (294833/1000000)⟩⟩, ⟨.polynomial 31, [35, 85, 81], ⟨489, true, (387291/1000000)⟩⟩, ⟨.polynomial 80, [85, 23, 19], ⟨158, true, (252461/500000)⟩⟩, ⟨.polynomial 81, [46, 82], ⟨248, true, (102263/500000)⟩⟩]
def state81 : List Endpoint := [⟨248, true, (102263/500000)⟩, ⟨158, true, (252461/500000)⟩, ⟨489, true, (387291/1000000)⟩, ⟨149, true, (294833/1000000)⟩, ⟨145, true, (142089/500000)⟩, ⟨139, true, (183877/500000)⟩, ⟨125, true, (61323/125000)⟩, ⟨245, true, (357703/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 36, [2, 62], ⟨468, true, (102053/500000)⟩⟩, ⟨.polynomial 38, [14], ⟨13, true, (205879/500000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (357911/500000)⟩⟩, ⟨.polynomial 82, [51], ⟨345, false, (136189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [85, 32, 106, 50, 17, 52, 8], ⟨156, true, (93329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 33, 107, 51, 106, 49, 44], ⟨567, true, (21869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [87, 34, 108, 52, 47, 57, 95], ⟨167, true, (20447/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 97, 37, 53, 61, 59, 91], ⟨678, true, (16811/100000)⟩⟩]
def state82 : List Endpoint := [⟨678, true, (16811/100000)⟩, ⟨167, true, (20447/125000)⟩, ⟨567, true, (21869/200000)⟩, ⟨156, true, (93329/250000)⟩, ⟨345, false, (136189/500000)⟩, ⟨134, false, (357911/500000)⟩, ⟨13, true, (205879/500000)⟩, ⟨468, true, (102053/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 95, 49, 109, 40, 103, 41], ⟨267, true, (59437/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 96, 50, 110, 21, 10], ⟨578, true, (171811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 33, 109, 41, 115, 18, 108], ⟨236, true, (127937/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 97, 31, 112, 27, 18, 60], ⟨247, true, (19629/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [83, 100, 47, 0, 83], ⟨279, false, (379637/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 98, 42, 46, 62, 16, 15], ⟨469, true, (374901/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 99, 43, 47, 49, 51, 98], ⟨679, true, (109673/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [81, 102, 66, 59, 13, 28], ⟨17, true, (7071/31250)⟩⟩]
def state83 : List Endpoint := [⟨17, true, (7071/31250)⟩, ⟨679, true, (109673/1000000)⟩, ⟨469, true, (374901/1000000)⟩, ⟨279, false, (379637/1000000)⟩, ⟨247, true, (19629/50000)⟩, ⟨236, true, (127937/1000000)⟩, ⟨578, true, (171811/1000000)⟩, ⟨267, true, (59437/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [82, 103, 67, 60, 12, 13], ⟨347, false, (110673/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [70, 10, 67, 108, 15, 72], ⟨36, true, (42359/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [71, 11, 68, 109, 15, 107], ⟨146, false, (210319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 106, 108, 58, 34, 122, 17], ⟨37, true, (232391/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [83, 57, 108, 109, 67, 30, 29], ⟨78, true, (90061/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [84, 58, 109, 110, 18, 86], ⟨137, false, (131267/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [85, 59, 110, 111, 114, 79, 67], ⟨378, true, (6987/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [83, 107, 109, 13, 71, 80, 28], ⟨137, true, (380623/1000000)⟩⟩]
def state84 : List Endpoint := [⟨137, true, (380623/1000000)⟩, ⟨378, true, (6987/40000)⟩, ⟨137, false, (131267/250000)⟩, ⟨78, true, (90061/200000)⟩, ⟨37, true, (232391/500000)⟩, ⟨146, false, (210319/500000)⟩, ⟨36, true, (42359/250000)⟩, ⟨347, false, (110673/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨137, true, (380623/1000000)⟩, ⟨378, true, (6987/40000)⟩, ⟨137, false, (131267/250000)⟩, ⟨78, true, (90061/200000)⟩, ⟨37, true, (232391/500000)⟩, ⟨146, false, (210319/500000)⟩, ⟨36, true, (42359/250000)⟩, ⟨347, false, (110673/250000)⟩, ⟨17, true, (7071/31250)⟩, ⟨679, true, (109673/1000000)⟩, ⟨469, true, (374901/1000000)⟩, ⟨279, false, (379637/1000000)⟩, ⟨247, true, (19629/50000)⟩, ⟨236, true, (127937/1000000)⟩, ⟨578, true, (171811/1000000)⟩, ⟨267, true, (59437/500000)⟩, ⟨678, true, (16811/100000)⟩, ⟨567, true, (21869/200000)⟩, ⟨156, true, (93329/250000)⟩, ⟨134, false, (357911/500000)⟩, ⟨13, true, (205879/500000)⟩, ⟨468, true, (102053/500000)⟩, ⟨248, true, (102263/500000)⟩, ⟨489, true, (387291/1000000)⟩, ⟨149, true, (294833/1000000)⟩, ⟨145, true, (142089/500000)⟩, ⟨139, true, (183877/500000)⟩, ⟨125, true, (61323/125000)⟩, ⟨245, true, (357703/1000000)⟩, ⟨59, true, (96259/250000)⟩, ⟨49, true, (545491/1000000)⟩, ⟨24, true, (319601/1000000)⟩, ⟨123, true, (302287/1000000)⟩, ⟨456, true, (171703/1000000)⟩, ⟨379, true, (2181/15625)⟩, ⟨689, true, (112059/500000)⟩, ⟨257, true, (68181/500000)⟩, ⟨346, true, (7541/40000)⟩, ⟨268, true, (150631/1000000)⟩, ⟨69, true, (20717/62500)⟩, ⟨56, true, (28563/125000)⟩, ⟨26, true, (133601/1000000)⟩, ⟨129, true, (66317/500000)⟩, ⟨356, true, (199813/1000000)⟩, ⟨14, true, (199791/500000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨169, false, (636473330471/2000000000000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨125, false, (1513188789847/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨124, false, (814484160017/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨49, false, (815869284219/1000000000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (138328525787/250000000000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1167140388499/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 35, 38, 40, 41, 42, 43, 46, 50, 52, 53, 54, 55, 56, 60, 64, 67, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 71, 73, 14, 43, 46, 77], ⟨367, true, (111657/1000000)⟩⟩, ⟨.polynomial 41, [16, 10], ⟨249, true, (735397/1000000)⟩⟩, ⟨.polynomial 42, [1, 19], ⟨135, true, (181963/250000)⟩⟩, ⟨.polynomial 0, [9, 92, 40], ⟨34, true, (450961/1000000)⟩⟩, ⟨.polynomial 44, [93, 90, 25], ⟨48, true, (195053/500000)⟩⟩, ⟨.polynomial 45, [93, 13, 79], ⟨15, true, (25767/62500)⟩⟩, ⟨.polynomial 116, [19, 21, 5], ⟨237, true, (89617/250000)⟩⟩, ⟨.polynomial 94, [22, 45, 23], ⟨278, true, (87523/200000)⟩⟩]
def state85 : List Endpoint := [⟨278, true, (87523/200000)⟩, ⟨237, true, (89617/250000)⟩, ⟨15, true, (25767/62500)⟩, ⟨48, true, (195053/500000)⟩, ⟨34, true, (450961/1000000)⟩, ⟨135, true, (181963/250000)⟩, ⟨249, true, (735397/1000000)⟩, ⟨367, true, (111657/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 53, [25, 81, 17], ⟨569, true, (156009/500000)⟩⟩, ⟨.polynomial 106, [23, 82, 80], ⟨589, true, (357811/1000000)⟩⟩, ⟨.polynomial 4, [41, 52, 101, 8, 70], ⟨29, true, (68007/500000)⟩⟩, ⟨.polynomial 95, [31, 10, 15, 89, 13], ⟨36, true, (169883/1000000)⟩⟩, ⟨.polynomial 5, [93, 57, 91, 9, 31], ⟨358, true, (153701/1000000)⟩⟩, ⟨.polynomial 113, [44, 38, 57, 41, 73], ⟨45, true, (286997/1000000)⟩⟩, ⟨.polynomial 57, [98, 37, 36, 38, 73], ⟨148, true, (165457/500000)⟩⟩, ⟨.polynomial 8, [105, 89, 103, 12, 79], ⟨357, true, (53089/250000)⟩⟩]
def state86 : List Endpoint := [⟨357, true, (53089/250000)⟩, ⟨148, true, (165457/500000)⟩, ⟨45, true, (286997/1000000)⟩, ⟨358, true, (153701/1000000)⟩, ⟨36, true, (169883/1000000)⟩, ⟨29, true, (68007/500000)⟩, ⟨589, true, (357811/1000000)⟩, ⟨569, true, (156009/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 85, [36, 41, 10, 96, 70], ⟨14, true, (401183/1000000)⟩⟩, ⟨.polynomial 58, [37, 91, 11, 17, 71], ⟨17, true, (226919/1000000)⟩⟩, ⟨.polynomial 117, [59, 9, 57, 100, 81], ⟨269, true, (99343/500000)⟩⟩, ⟨.polynomial 10, [97, 10, 96, 37, 66], ⟨356, true, (100139/500000)⟩⟩, ⟨.polynomial 86, [32, 94, 56, 96, 77], ⟨457, true, (98561/1000000)⟩⟩, ⟨.polynomial 98, [33, 92, 13, 96, 32], ⟨478, true, (203373/1000000)⟩⟩, ⟨.polynomial 87, [22, 97, 56, 98, 29], ⟨179, true, (27321/250000)⟩⟩, ⟨.polynomial 11, [12, 47, 110, 21, 88], ⟨129, true, (66489/500000)⟩⟩]
def state87 : List Endpoint := [⟨129, true, (66489/500000)⟩, ⟨179, true, (27321/250000)⟩, ⟨478, true, (203373/1000000)⟩, ⟨457, true, (98561/1000000)⟩, ⟨356, true, (100139/500000)⟩, ⟨269, true, (99343/500000)⟩, ⟨17, true, (226919/1000000)⟩, ⟨14, true, (401183/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 60, [22, 33, 5, 99, 74], ⟨279, true, (204871/1000000)⟩⟩, ⟨.polynomial 118, [103, 113, 24, 19, 25, 65, 92], ⟨167, true, (164663/1000000)⟩⟩, ⟨.polynomial 107, [104, 55, 103, 20, 52, 66, 93], ⟨169, true, (91937/500000)⟩⟩, ⟨.polynomial 62, [24, 68, 21, 40, 47, 109, 94], ⟨126, true, (10943/50000)⟩⟩, ⟨.polynomial 99, [59, 106, 111, 48, 117, 60, 47], ⟨26, true, (134291/1000000)⟩⟩, ⟨.polynomial 63, [15, 107, 62, 49, 118, 26, 48], ⟨56, true, (230617/1000000)⟩⟩, ⟨.polynomial 64, [119, 56, 40, 50, 60, 108, 49], ⟨69, true, (334301/1000000)⟩⟩, ⟨.polynomial 65, [114, 76, 52, 63, 53, 109, 50], ⟨268, true, (152127/1000000)⟩⟩]
def state88 : List Endpoint := [⟨268, true, (152127/1000000)⟩, ⟨69, true, (334301/1000000)⟩, ⟨56, true, (230617/1000000)⟩, ⟨26, true, (134291/1000000)⟩, ⟨126, true, (10943/50000)⟩, ⟨169, true, (91937/500000)⟩, ⟨167, true, (164663/1000000)⟩, ⟨279, true, (204871/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 100, [27, 109, 55, 20, 62, 78, 93], ⟨346, true, (190183/1000000)⟩⟩, ⟨.polynomial 114, [60, 122, 27, 116, 124, 66, 38], ⟨25, true, (237577/1000000)⟩⟩, ⟨.polynomial 115, [0, 110, 28, 46, 125, 13, 92], ⟨47, true, (63809/250000)⟩⟩, ⟨.polynomial 102, [66, 108, 33, 123, 24, 14, 100], ⟨257, true, (136689/1000000)⟩⟩, ⟨.polynomial 90, [57, 109, 71, 15, 59, 53, 86], ⟨578, true, (172401/1000000)⟩⟩, ⟨.polynomial 70, [118, 109, 62, 83, 34, 58, 56], ⟨568, true, (272127/1000000)⟩⟩, ⟨.polynomial 71, [23, 115, 83, 48, 117, 11, 57], ⟨689, true, (5639/25000)⟩⟩, ⟨.polynomial 109, [123, 110, 63, 31, 15, 17, 98], ⟨178, true, (121553/500000)⟩⟩]
def state89 : List Endpoint := [⟨178, true, (121553/500000)⟩, ⟨689, true, (5639/25000)⟩, ⟨568, true, (272127/1000000)⟩, ⟨578, true, (172401/1000000)⟩, ⟨257, true, (136689/1000000)⟩, ⟨47, true, (63809/250000)⟩, ⟨25, true, (237577/1000000)⟩, ⟨346, true, (190183/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨178, true, (121553/500000)⟩, ⟨689, true, (5639/25000)⟩, ⟨568, true, (272127/1000000)⟩, ⟨578, true, (172401/1000000)⟩, ⟨257, true, (136689/1000000)⟩, ⟨47, true, (63809/250000)⟩, ⟨346, true, (190183/1000000)⟩, ⟨268, true, (152127/1000000)⟩, ⟨69, true, (334301/1000000)⟩, ⟨56, true, (230617/1000000)⟩, ⟨26, true, (134291/1000000)⟩, ⟨126, true, (10943/50000)⟩, ⟨169, true, (91937/500000)⟩, ⟨167, true, (164663/1000000)⟩, ⟨279, true, (204871/1000000)⟩, ⟨179, true, (27321/250000)⟩, ⟨478, true, (203373/1000000)⟩, ⟨457, true, (98561/1000000)⟩, ⟨356, true, (100139/500000)⟩, ⟨17, true, (226919/1000000)⟩, ⟨14, true, (401183/1000000)⟩, ⟨357, true, (53089/250000)⟩, ⟨358, true, (153701/1000000)⟩, ⟨36, true, (169883/1000000)⟩, ⟨589, true, (357811/1000000)⟩, ⟨237, true, (89617/250000)⟩, ⟨48, true, (195053/500000)⟩, ⟨34, true, (450961/1000000)⟩, ⟨135, true, (181963/250000)⟩, ⟨249, true, (735397/1000000)⟩, ⟨367, true, (111657/1000000)⟩, ⟨137, true, (380623/1000000)⟩, ⟨378, true, (6987/40000)⟩, ⟨137, false, (131267/250000)⟩, ⟨78, true, (90061/200000)⟩, ⟨134, false, (357911/500000)⟩, ⟨13, true, (205879/500000)⟩, ⟨489, true, (387291/1000000)⟩, ⟨245, true, (357703/1000000)⟩, ⟨379, true, (2181/15625)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨145, false, (111671474213/250000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨289, false, (865217/1000000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨249, false, (865217/1000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨59, false, (632791680939/1000000000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨15, false, (37099187431/62500000000)⟩, ⟨39, false, (798052562087/1000000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨12, false, (100500159887/500000000000)⟩, ⟨24, false, (242260268963/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (156887/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 27, 28, 30, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 59, 60, 63, 68, 74, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 91, [27, 15, 20, 39, 36, 66, 35], ⟨79, true, (200573/1000000)⟩⟩, ⟨.polynomial 72, [29, 63, 41, 65, 23, 16, 44], ⟨379, true, (34929/250000)⟩⟩, ⟨.polynomial 110, [40, 3, 74, 39, 75, 26, 51], ⟨456, true, (173341/1000000)⟩⟩, ⟨.polynomial 103, [84, 63, 39], ⟨123, true, (303757/1000000)⟩⟩, ⟨.polynomial 104, [14, 82, 77], ⟨24, true, (320291/1000000)⟩⟩, ⟨.polynomial 73, [28, 83, 11], ⟨34, true, (226533/500000)⟩⟩, ⟨.polynomial 74, [11, 5, 72], ⟨49, true, (548809/1000000)⟩⟩, ⟨.polynomial 25, [84, 26, 72], ⟨15, true, (412919/1000000)⟩⟩]
def state90 : List Endpoint := [⟨15, true, (412919/1000000)⟩, ⟨49, true, (548809/1000000)⟩, ⟨34, true, (226533/500000)⟩, ⟨24, true, (320291/1000000)⟩, ⟨123, true, (303757/1000000)⟩, ⟨456, true, (173341/1000000)⟩, ⟨379, true, (34929/250000)⟩, ⟨79, true, (200573/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 75, [17, 83, 10], ⟨58, true, (18617/31250)⟩⟩, ⟨.polynomial 78, [82, 81, 6], ⟨245, true, (359341/1000000)⟩⟩, ⟨.polynomial 29, [79, 78, 22], ⟨139, true, (184937/500000)⟩⟩, ⟨.polynomial 92, [28, 78, 76], ⟨145, true, (284561/1000000)⟩⟩, ⟨.polynomial 93, [79, 78, 27], ⟨149, true, (73821/250000)⟩⟩, ⟨.polynomial 31, [29, 79, 75], ⟨489, true, (389373/1000000)⟩⟩, ⟨.polynomial 80, [79, 17, 14], ⟨158, true, (508507/1000000)⟩⟩, ⟨.polynomial 81, [41, 76], ⟨248, true, (205341/1000000)⟩⟩]
def state91 : List Endpoint := [⟨248, true, (205341/1000000)⟩, ⟨158, true, (508507/1000000)⟩, ⟨489, true, (389373/1000000)⟩, ⟨149, true, (73821/250000)⟩, ⟨145, true, (284561/1000000)⟩, ⟨139, true, (184937/500000)⟩, ⟨245, true, (359341/1000000)⟩, ⟨58, true, (18617/31250)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 36, [2, 60], ⟨468, true, (205203/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨13, true, (412919/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (715439/1000000)⟩⟩, ⟨.polynomial 82, [47], ⟨345, false, (68037/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 26, 98, 43, 97, 41, 37], ⟨567, true, (109443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [78, 89, 29, 44, 55, 53, 83], ⟨678, true, (168851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 87, 41, 99, 32, 94, 33], ⟨267, true, (29797/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [79, 88, 42, 100, 14, 8], ⟨578, true, (10813/62500)⟩⟩]
def state92 : List Endpoint := [⟨578, true, (10813/62500)⟩, ⟨267, true, (29797/250000)⟩, ⟨678, true, (168851/1000000)⟩, ⟨567, true, (109443/1000000)⟩, ⟨345, false, (68037/250000)⟩, ⟨134, false, (715439/1000000)⟩, ⟨13, true, (412919/1000000)⟩, ⟨468, true, (205203/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [78, 88, 23, 101, 19, 14, 53], ⟨247, true, (15747/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [77, 91, 39, 0, 77], ⟨279, false, (189271/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 89, 33, 37, 55, 13, 12], ⟨469, true, (376019/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [77, 90, 34, 38, 41, 42, 89], ⟨679, true, (109903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [76, 93, 59, 49, 10, 20], ⟨17, true, (227331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [77, 94, 60, 50, 9, 10], ⟨347, false, (220983/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [63, 43, 60, 99, 26, 55], ⟨236, true, (64043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [77, 96, 98, 48, 25, 110, 13], ⟨37, true, (465963/1000000)⟩⟩]
def state93 : List Endpoint := [⟨37, true, (465963/1000000)⟩, ⟨236, true, (64043/500000)⟩, ⟨347, false, (220983/500000)⟩, ⟨17, true, (227331/1000000)⟩, ⟨679, true, (109903/1000000)⟩, ⟨469, true, (376019/1000000)⟩, ⟨279, false, (189271/500000)⟩, ⟨247, true, (15747/40000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨37, true, (465963/1000000)⟩, ⟨236, true, (64043/500000)⟩, ⟨347, false, (220983/500000)⟩, ⟨17, true, (227331/1000000)⟩, ⟨679, true, (109903/1000000)⟩, ⟨469, true, (376019/1000000)⟩, ⟨279, false, (189271/500000)⟩, ⟨247, true, (15747/40000)⟩, ⟨578, true, (10813/62500)⟩, ⟨267, true, (29797/250000)⟩, ⟨678, true, (168851/1000000)⟩, ⟨567, true, (109443/1000000)⟩, ⟨345, false, (68037/250000)⟩, ⟨134, false, (715439/1000000)⟩, ⟨13, true, (412919/1000000)⟩, ⟨468, true, (205203/1000000)⟩, ⟨248, true, (205341/1000000)⟩, ⟨489, true, (389373/1000000)⟩, ⟨145, true, (284561/1000000)⟩, ⟨139, true, (184937/500000)⟩, ⟨49, true, (548809/1000000)⟩, ⟨24, true, (320291/1000000)⟩, ⟨123, true, (303757/1000000)⟩, ⟨379, true, (34929/250000)⟩, ⟨257, true, (136689/1000000)⟩, ⟨268, true, (152127/1000000)⟩, ⟨69, true, (334301/1000000)⟩, ⟨26, true, (134291/1000000)⟩, ⟨179, true, (27321/250000)⟩, ⟨356, true, (100139/500000)⟩, ⟨135, true, (181963/250000)⟩, ⟨138, true, (12119/40000)⟩, ⟨368, true, (4679/40000)⟩, ⟨589, false, (651936104523/1000000000000)⟩, ⟨158, false, (50398332149/62500000000)⟩, ⟨469, false, (967736216263/2000000000000)⟩, ⟨149, false, (420790346339/1000000000000)⟩, ⟨139, false, (568551863891/1000000000000)⟩, ⟨135, false, (215069/250000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨127, false, (998191908151/2000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨56, false, (182480211649/500000000000)⟩, ⟨35, false, (215069/250000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (34931/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 27, 28, 30, 36, 39, 40, 42, 47, 50, 60, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 85, 87, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [36, 28, 49, 50, 13, 37], ⟨137, false, (262427/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [34, 46, 48, 9, 31, 32, 20], ⟨137, true, (381337/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [35, 47, 49, 10, 31, 34, 53], ⟨367, true, (111723/1000000)⟩⟩, ⟨.polynomial 41, [12, 7], ⟨249, true, (735941/1000000)⟩⟩, ⟨.polynomial 42, [1, 15], ⟨135, true, (45501/62500)⟩⟩, ⟨.polynomial 44, [66, 63, 20], ⟨48, true, (391203/1000000)⟩⟩, ⟨.polynomial 45, [66, 9, 54], ⟨15, true, (413331/1000000)⟩⟩, ⟨.polynomial 116, [8, 16, 4], ⟨237, true, (358997/1000000)⟩⟩]
def state94 : List Endpoint := [⟨237, true, (358997/1000000)⟩, ⟨15, true, (413331/1000000)⟩, ⟨48, true, (391203/1000000)⟩, ⟨135, true, (45501/62500)⟩, ⟨249, true, (735941/1000000)⟩, ⟨367, true, (111723/1000000)⟩, ⟨137, true, (381337/1000000)⟩, ⟨137, false, (262427/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 94, [17, 33, 18], ⟨278, true, (220083/500000)⟩⟩, ⟨.polynomial 53, [20, 56, 13], ⟨569, true, (156173/500000)⟩⟩, ⟨.polynomial 95, [24, 7, 10, 62, 9], ⟨36, true, (8523/50000)⟩⟩, ⟨.polynomial 119, [33, 8, 3, 63, 10], ⟨236, true, (12827/100000)⟩⟩, ⟨.polynomial 5, [66, 43, 65, 7, 25], ⟨358, true, (30761/200000)⟩⟩, ⟨.polynomial 120, [25, 47, 0, 31, 8], ⟨458, false, (120661/500000)⟩⟩, ⟨.polynomial 58, [28, 62, 7, 12, 52], ⟨17, true, (14241/62500)⟩⟩, ⟨.polynomial 117, [42, 5, 41, 70, 57], ⟨269, true, (100059/500000)⟩⟩]
def state95 : List Endpoint := [⟨269, true, (100059/500000)⟩, ⟨17, true, (14241/62500)⟩, ⟨458, false, (120661/500000)⟩, ⟨358, true, (30761/200000)⟩, ⟨236, true, (12827/100000)⟩, ⟨36, true, (8523/50000)⟩, ⟨569, true, (156173/500000)⟩, ⟨278, true, (220083/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 86, [23, 64, 40, 66, 56], ⟨457, true, (49413/500000)⟩⟩, ⟨.polynomial 98, [24, 62, 8, 66, 23], ⟨478, true, (204857/1000000)⟩⟩, ⟨.polynomial 87, [16, 67, 41, 68, 20], ⟨179, true, (109641/1000000)⟩⟩, ⟨.polynomial 60, [15, 23, 3, 68, 54], ⟨279, true, (10281/50000)⟩⟩, ⟨.polynomial 62, [15, 47, 13, 8, 34, 75, 63], ⟨126, true, (27489/125000)⟩⟩, ⟨.polynomial 99, [42, 73, 77, 35, 82, 43, 34], ⟨26, true, (26959/200000)⟩⟩, ⟨.polynomial 64, [83, 41, 27, 36, 42, 74, 35], ⟨69, true, (8411/25000)⟩⟩, ⟨.polynomial 65, [79, 54, 38, 45, 39, 75, 36], ⟨268, true, (153199/1000000)⟩⟩]
def state96 : List Endpoint := [⟨268, true, (153199/1000000)⟩, ⟨69, true, (8411/25000)⟩, ⟨26, true, (26959/200000)⟩, ⟨126, true, (27489/125000)⟩, ⟨279, true, (10281/50000)⟩, ⟨179, true, (109641/1000000)⟩, ⟨478, true, (204857/1000000)⟩, ⟨457, true, (49413/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨268, true, (153199/1000000)⟩, ⟨69, true, (8411/25000)⟩, ⟨26, true, (26959/200000)⟩, ⟨126, true, (27489/125000)⟩, ⟨279, true, (10281/50000)⟩, ⟨179, true, (109641/1000000)⟩, ⟨478, true, (204857/1000000)⟩, ⟨457, true, (49413/500000)⟩, ⟨17, true, (14241/62500)⟩, ⟨458, false, (120661/500000)⟩, ⟨36, true, (8523/50000)⟩, ⟨569, true, (156173/500000)⟩, ⟨48, true, (391203/1000000)⟩, ⟨135, true, (45501/62500)⟩, ⟨249, true, (735941/1000000)⟩, ⟨489, true, (389373/1000000)⟩, ⟨49, true, (548809/1000000)⟩, ⟨368, true, (4679/40000)⟩, ⟨128, false, (762027694681/1000000000000)⟩, ⟨89, false, (872223/1000000)⟩, ⟨34, false, (45779982619/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 18, 19, 20, 41, 44, 56, 63, 65, 68, 69, 70, 72, 73, 74, 75, 77, 79, 80, 81, 83, 84, 85, 86, 87] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 100, [12, 26, 15, 10, 16, 17, 19], ⟨346, true, (191409/1000000)⟩⟩, ⟨.polynomial 104, [3, 34, 30], ⟨24, true, (64159/200000)⟩⟩, ⟨.polynomial 121, [12, 3, 28], ⟨39, true, (5999/10000)⟩⟩, ⟨.polynomial 25, [35, 11, 26], ⟨15, true, (12933/31250)⟩⟩, ⟨.polynomial 92, [11, 29, 27], ⟨145, true, (142413/500000)⟩⟩, ⟨.polynomial 93, [30, 29, 10], ⟨149, true, (295641/1000000)⟩⟩, ⟨.polynomial 31, [12, 30, 27], ⟨489, true, (390857/1000000)⟩⟩, ⟨.polynomial 38, [3], ⟨13, true, (12933/31250)⟩⟩]
def state97 : List Endpoint := [⟨13, true, (12933/31250)⟩, ⟨489, true, (390857/1000000)⟩, ⟨149, true, (295641/1000000)⟩, ⟨145, true, (142413/500000)⟩, ⟨15, true, (12933/31250)⟩, ⟨39, true, (5999/10000)⟩, ⟨24, true, (64159/200000)⟩, ⟨346, true, (191409/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 39, [3], ⟨134, false, (357587/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [29, 8, 42, 19, 5, 22, 4], ⟨156, true, (374813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [28, 32, 10, 13, 24, 4, 3], ⟨469, true, (188427/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [29, 33, 11, 14, 15, 16, 32], ⟨679, true, (110089/1000000)⟩⟩]
def state98 : List Endpoint := [⟨679, true, (110089/1000000)⟩, ⟨469, true, (188427/500000)⟩, ⟨156, true, (374813/1000000)⟩, ⟨134, false, (357587/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-5999/10000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-12933/31250),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-391203/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-735941/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((357587/500000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-45501/62500),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-390857/1000000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((357587/500000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-295641/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-156173/500000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-374813/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-110089/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-8411/25000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-188427/500000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[10]), ((-425839/500000),[])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-64159/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (5999/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((5999/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (12933/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((12933/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (391203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((391203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (735941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((735941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (357587/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((357587/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (45501/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((45501/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (390857/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((390857/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (142413/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((142413/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (295641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((295641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (156173/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((156173/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (374813/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((374813/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (110089/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((110089/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (8411/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((8411/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (188427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((188427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (120661/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((120661/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨24, true, (64159/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((64159/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((137107/1000000),(75213/250000)), ((146349/1000000),(582613/2000000)), ((325677/500000),(170679/200000)), ((4727/8000),(11957/15625)), ((325677/500000),(170679/200000)), ((4973/8000),(77257/100000)), ((429409/1000000),(57279/100000)), ((749529/2000000),(237559/500000)), ((387957/1000000),(72981/125000)), ((689303/1000000),(208951/250000)), ((425839/500000),1), ((130893/1000000),(174989/500000)), ((146349/1000000),(175927/500000)), ((180433/200000),1)]

def box0 : Box := [((32047/250000),(3367/10000)), ((134863/1000000),(582613/2000000)), ((633217/1000000),(215069/250000)), ((136471/250000),(198343/250000)), ((156887/250000),(215069/250000)), ((609261/1000000),(817773/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(516779/1000000)), ((360117/1000000),(300371/500000)), ((648049/1000000),(211159/250000)), ((419189/500000),1), ((64101/500000),(402169/1000000)), ((134863/1000000),(373307/1000000)), ((107873/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(32047/250000)⟩, ⟨1,1,true,(134863/1000000)⟩, ⟨2,2,true,(633217/1000000)⟩, ⟨3,0,false,(3367/10000)⟩, ⟨3,5,true,(609261/1000000)⟩, ⟨4,11,false,(402169/1000000)⟩, ⟨5,12,true,(134863/1000000)⟩, ⟨6,11,true,(64101/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((32047/250000),(3367/10000)), ((134863/1000000),(582613/2000000)), ((633217/1000000),(860187/1000000)), ((136471/250000),(386957/500000)), ((2573/4000),(215069/250000)), ((609261/1000000),(798047/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(516779/1000000)), ((360117/1000000),(300371/500000)), ((648049/1000000),(211159/250000)), ((419189/500000),1), ((64101/500000),(183243/500000)), ((134863/1000000),(23221/62500)), ((176271/200000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(23221/62500)⟩, ⟨8,2,false,(860187/1000000)⟩, ⟨9,3,false,(776523/1000000)⟩, ⟨10,4,true,(2573/4000)⟩, ⟨11,11,false,(183243/500000)⟩, ⟨12,3,false,(386957/500000)⟩, ⟨13,5,false,(798047/1000000)⟩, ⟨13,13,true,(176271/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((32047/250000),(3367/10000)), ((134863/1000000),(582613/2000000)), ((633217/1000000),(860187/1000000)), ((35049/62500),(386957/500000)), ((2573/4000),(215069/250000)), ((609261/1000000),(798047/1000000)), ((411107/1000000),(58489/100000)), ((749529/2000000),(499423/1000000)), ((74719/200000),(74721/125000)), ((664187/1000000),(210519/250000)), ((419189/500000),1), ((64101/500000),(183243/500000)), ((134863/1000000),(360711/1000000)), ((176271/200000),1)]
def cutGroup2 : List Cut := [⟨14,12,false,(360711/1000000)⟩, ⟨15,7,false,(499663/1000000)⟩, ⟨16,9,false,(210519/250000)⟩, ⟨17,8,true,(74719/200000)⟩, ⟨18,9,true,(664187/1000000)⟩, ⟨19,8,false,(74721/125000)⟩, ⟨20,3,true,(35049/62500)⟩, ⟨20,7,false,(499423/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64109/500000),(3367/10000)), ((134863/1000000),(582613/2000000)), ((2573/4000),(860187/1000000)), ((35049/62500),(386957/500000)), ((2573/4000),(860187/1000000)), ((609261/1000000),(798047/1000000)), ((106013/250000),(290001/500000)), ((749529/2000000),(244413/500000)), ((74719/200000),(74721/125000)), ((664187/1000000),(210519/250000)), ((425839/500000),1), ((64101/500000),(183243/500000)), ((134863/1000000),(360711/1000000)), ((176271/200000),1)]
def cutGroup3 : List Cut := [⟨21,6,true,(104597/250000)⟩, ⟨22,6,false,(290001/500000)⟩, ⟨23,6,true,(106013/250000)⟩, ⟨24,7,false,(244413/500000)⟩, ⟨25,2,true,(2573/4000)⟩, ⟨25,4,false,(860187/1000000)⟩, ⟨26,10,true,(425839/500000)⟩, ⟨27,0,true,(64109/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134541/1000000),(3367/10000)), ((35041/250000),(582613/2000000)), ((2573/4000),(85597/100000)), ((35049/62500),(386957/500000)), ((2573/4000),(85597/100000)), ((609261/1000000),(798047/1000000)), ((106013/250000),(290001/500000)), ((749529/2000000),(244413/500000)), ((74719/200000),(74721/125000)), ((664187/1000000),(210519/250000)), ((425839/500000),1), ((64109/500000),(183243/500000)), ((138841/1000000),(360711/1000000)), ((176271/200000),1)]
def cutGroup4 : List Cut := [⟨28,11,true,(64109/500000)⟩, ⟨29,2,false,(85597/100000)⟩, ⟨30,4,false,(85597/100000)⟩, ⟨31,12,true,(138841/1000000)⟩, ⟨32,1,true,(138841/1000000)⟩, ⟨0,0,true,(129683/1000000)⟩, ⟨33,0,true,(134541/1000000)⟩, ⟨1,1,true,(35041/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134541/1000000),(157277/500000)), ((35041/250000),(582613/2000000)), ((2573/4000),(855589/1000000)), ((35049/62500),(769049/1000000)), ((649171/1000000),(85597/100000)), ((309017/500000),(798047/1000000)), ((106013/250000),(290001/500000)), ((749529/2000000),(244413/500000)), ((74719/200000),(74721/125000)), ((664187/1000000),(210519/250000)), ((425839/500000),1), ((129923/1000000),(354317/1000000)), ((35041/250000),(360711/1000000)), ((176271/200000),1)]
def cutGroup5 : List Cut := [⟨3,0,false,(157277/500000)⟩, ⟨3,5,true,(309017/500000)⟩, ⟨5,12,true,(35041/250000)⟩, ⟨6,11,true,(129923/1000000)⟩, ⟨8,2,false,(855589/1000000)⟩, ⟨9,3,false,(769049/1000000)⟩, ⟨10,4,true,(649171/1000000)⟩, ⟨11,11,false,(354317/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134541/1000000),(157277/500000)), ((35041/250000),(582613/2000000)), ((2573/4000),(855589/1000000)), ((35049/62500),(767671/1000000)), ((649171/1000000),(85597/100000)), ((309017/500000),(78537/100000)), ((106013/250000),(290001/500000)), ((749529/2000000),(244413/500000)), ((47721/125000),(9219/15625)), ((676811/1000000),(419873/500000)), ((425839/500000),1), ((129923/1000000),(354317/1000000)), ((35041/250000),(71281/200000)), ((27907/31250),1)]
def cutGroup6 : List Cut := [⟨12,3,false,(767671/1000000)⟩, ⟨13,5,false,(78537/100000)⟩, ⟨13,13,true,(27907/31250)⟩, ⟨14,12,false,(71281/200000)⟩, ⟨16,9,false,(419873/500000)⟩, ⟨17,8,true,(47721/125000)⟩, ⟨18,9,true,(676811/1000000)⟩, ⟨19,8,false,(9219/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134541/1000000),(157277/500000)), ((35041/250000),(582613/2000000)), ((649171/1000000),(855589/1000000)), ((578709/1000000),(767671/1000000)), ((649171/1000000),(855589/1000000)), ((309017/500000),(78537/100000)), ((213823/500000),(575513/1000000)), ((749529/2000000),(484037/1000000)), ((47721/125000),(9219/15625)), ((676811/1000000),(419873/500000)), ((425839/500000),1), ((16249/125000),(354317/1000000)), ((35041/250000),(71281/200000)), ((27907/31250),1)]
def cutGroup7 : List Cut := [⟨20,3,true,(578709/1000000)⟩, ⟨20,7,false,(484363/1000000)⟩, ⟨22,6,false,(575513/1000000)⟩, ⟨23,6,true,(213823/500000)⟩, ⟨24,7,false,(484037/1000000)⟩, ⟨25,2,true,(649171/1000000)⟩, ⟨25,4,false,(855589/1000000)⟩, ⟨28,11,true,(16249/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((137107/1000000),(75213/250000)), ((7173/50000),(582613/2000000)), ((649171/1000000),(854159/1000000)), ((578709/1000000),(767671/1000000)), ((649171/1000000),(854159/1000000)), ((4973/8000),(78537/100000)), ((213823/500000),(575513/1000000)), ((749529/2000000),(484037/1000000)), ((47721/125000),(9219/15625)), ((676811/1000000),(419873/500000)), ((425839/500000),1), ((16249/125000),(354317/1000000)), ((71447/500000),(71281/200000)), ((27907/31250),1)]
def cutGroup8 : List Cut := [⟨29,2,false,(854159/1000000)⟩, ⟨30,4,false,(854159/1000000)⟩, ⟨31,12,true,(71447/500000)⟩, ⟨32,1,true,(71447/500000)⟩, ⟨33,0,true,(137107/1000000)⟩, ⟨1,1,true,(7173/50000)⟩, ⟨3,0,false,(75213/250000)⟩, ⟨3,5,true,(4973/8000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((137107/1000000),(75213/250000)), ((7173/50000),(582613/2000000)), ((649171/1000000),(853961/1000000)), ((578709/1000000),(11957/15625)), ((325677/500000),(854159/1000000)), ((4973/8000),(78537/100000)), ((213823/500000),(575513/1000000)), ((749529/2000000),(484037/1000000)), ((47721/125000),(9219/15625)), ((676811/1000000),(419873/500000)), ((425839/500000),1), ((130857/1000000),(174989/500000)), ((7173/50000),(175927/500000)), ((27907/31250),1)]
def cutGroup9 : List Cut := [⟨5,12,true,(7173/50000)⟩, ⟨6,11,true,(130857/1000000)⟩, ⟨7,12,false,(175927/500000)⟩, ⟨8,2,false,(853961/1000000)⟩, ⟨9,3,false,(765731/1000000)⟩, ⟨10,4,true,(325677/500000)⟩, ⟨11,11,false,(174989/500000)⟩, ⟨12,3,false,(11957/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((137107/1000000),(75213/250000)), ((7173/50000),(582613/2000000)), ((649171/1000000),(853961/1000000)), ((4727/8000),(11957/15625)), ((325677/500000),(854159/1000000)), ((4973/8000),(77257/100000)), ((213823/500000),(575513/1000000)), ((749529/2000000),(237559/500000)), ((387957/1000000),(72981/125000)), ((689303/1000000),(208951/250000)), ((425839/500000),1), ((130857/1000000),(174989/500000)), ((7173/50000),(175927/500000)), ((180433/200000),1)]
def cutGroup10 : List Cut := [⟨13,5,false,(77257/100000)⟩, ⟨13,13,true,(180433/200000)⟩, ⟨16,9,false,(208951/250000)⟩, ⟨17,8,true,(387957/1000000)⟩, ⟨18,9,true,(689303/1000000)⟩, ⟨19,8,false,(72981/125000)⟩, ⟨20,3,true,(4727/8000)⟩, ⟨20,7,false,(237559/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((137107/1000000),(75213/250000)), ((7173/50000),(582613/2000000)), ((325677/500000),(170679/200000)), ((4727/8000),(11957/15625)), ((325677/500000),(170679/200000)), ((4973/8000),(77257/100000)), ((429409/1000000),(57279/100000)), ((749529/2000000),(237559/500000)), ((387957/1000000),(72981/125000)), ((689303/1000000),(208951/250000)), ((425839/500000),1), ((130893/1000000),(174989/500000)), ((146349/1000000),(175927/500000)), ((180433/200000),1)]
def cutGroup11 : List Cut := [⟨22,6,false,(57279/100000)⟩, ⟨23,6,true,(429409/1000000)⟩, ⟨25,2,true,(325677/500000)⟩, ⟨25,4,false,(853961/1000000)⟩, ⟨28,11,true,(130893/1000000)⟩, ⟨29,2,false,(170679/200000)⟩, ⟨30,4,false,(170679/200000)⟩, ⟨31,12,true,(146349/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨32,1,true,(146349/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact coordinate_bounds p hbox hs hstate98


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-177331758993/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-184868376009/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-3666072631/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-196893024853/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-30215305393/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-45058586533/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-253628960501/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((17879507697/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-780077205527/4000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-251068377747/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-89195450119/800000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-113553066791/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-104006818711/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-4881712193/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19193196159/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-315158299/3906250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((27693369489/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (628841728097/1000000000000)⟩, ⟨569, false, (442070259333/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨148, false, (158860253421/250000000000)⟩, ⟨146, false, (197330683651/500000000000)⟩, ⟨456, false, (154394552129/500000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨359, false, (353523/500000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (99181062103/1000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨158, true, (117238529277/250000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (12531221043/125000000000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (14282291057/100000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (13016192497/50000000000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨289, true, (193742904537/400000000000)⟩, ⟨268, true, (89195450119/800000000000)⟩, ⟨129, true, (26406189117/200000000000)⟩, ⟨126, true, (780077205527/4000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨234, true, (680777813/3200000000)⟩, ⟨89, true, (49483987361/100000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (124446130761/1000000000000)⟩, ⟨58, true, (553243937409/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (54739176227/125000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (320773/1000000)⟩, ⟨45, true, (15141738779/50000000000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨26, true, (187311834461/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (628841728097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((628841728097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (442070259333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((442070259333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (39858161757/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((39858161757/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (187901941749/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((187901941749/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (576336666249/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((576336666249/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (934568017381/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((934568017381/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (778389021/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((778389021/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (158860253421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((158860253421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (197330683651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((197330683651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (154394552129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((154394552129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (323693517/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((323693517/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4332996607/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4332996607/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (353523/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((353523/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (170679/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((170679/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2297187707/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2297187707/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (22116533333/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((22116533333/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (853651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((853651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (11105063803/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((11105063803/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (145111842489/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((145111842489/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (853651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((853651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (385749216311/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((385749216311/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (353523/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((353523/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (216269855189/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((216269855189/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (635463/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((635463/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (305052522039/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((305052522039/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (86819599653/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((86819599653/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (108460189377/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((108460189377/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (99560563371/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((99560563371/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (635463/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((635463/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (784630218113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((784630218113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (170679/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((170679/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (34858261221/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((34858261221/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (370229004819/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((370229004819/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (218066786687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((218066786687/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (26589525399/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((26589525399/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (99181062103/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-99181062103/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (117238529277/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-117238529277/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (12531221043/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-12531221043/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (14282291057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-14282291057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (13016192497/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-13016192497/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (476306483/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-476306483/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (29321/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-29321/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (193742904537/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-193742904537/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,6,8) false (89195450119/800000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-89195450119/800000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (26406189117/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-26406189117/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (780077205527/4000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-780077205527/4000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4901338601/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4901338601/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (107946417051/800000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-107946417051/800000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (680777813/3200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-680777813/3200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (49483987361/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-49483987361/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (124446130761/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-124446130761/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (553243937409/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553243937409/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (54739176227/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-54739176227/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (320773/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-320773/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (15141738779/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-15141738779/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (177331758993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-177331758993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (325677/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-325677/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (187311834461/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-187311834461/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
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
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(-1,[49, 789]), (1,[79, 489]), (-1,[89, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (1,[169, 34]), (-1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 6 3 4 8 9
def clause : Clause := [[(-1,[348, 169]), (-1,[489, 136]), (1,[389, 146]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (5,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(1,[346]), (-1,[369]), (-1,[349]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (1,[467, 289]), (-1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨4,1,6,8,9⟩
def clause : Clause := [[(-1,[146, 489]), (1,[148, 469]), (-1,[149, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 8 0 2 4 1
def clause : Clause := [[(-1,[24, 138]), (1,[124, 38]), (-1,[14, 238]), (1,[12, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(1,[468]), (-1,[489]), (1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨5,0,4,1,6⟩
def clause : Clause := [[(1,[45, 156]), (-1,[15, 456]), (-1,[56, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [[(-1,[145, 567]), (-1,[456, 157]), (1,[457, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨9,3,4,1,8⟩
def clause : Clause := [[(1,[349, 189]), (-1,[139, 489]), (-1,[389, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 9 3 4 1 8
def clause : Clause := [[(1,[134, 89]), (-1,[148, 39]), (-1,[138, 49]), (-1,[348, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (1,[146, 89]), (-1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(1,[678]), (-1,[689]), (1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(1,[23, 345]), (-1,[34, 235]), (1,[35, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨9,0,3,4,8⟩
def clause : Clause := [[(-1,[39, 489]), (-1,[49, 389]), (1,[89, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨9,3,4,1,7⟩
def clause : Clause := [[(1,[349, 179]), (-1,[139, 479]), (-1,[379, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 5 4 1 6 8
def clause : Clause := [[(1,[146, 58]), (-1,[168, 45]), (-1,[468, 15]), (-1,[148, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 7 4 5 1 6
def clause : Clause := [[(-1,[145, 67]), (1,[156, 47]), (-1,[146, 57]), (-1,[456, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 8 9 0 3 4 1
def clause : Clause := [[(-1,[34, 189]), (1,[134, 89]), (-1,[14, 389]), (-1,[13, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 8 9 0 1 6 7
def clause : Clause := [[(-1,[16, 789]), (1,[167, 89]), (-1,[67, 189]), (-1,[17, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (0,3,8,9)
def clause : Clause := [[(1,[38]), (1,[89]), (-1,[39]), (-1,[389])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (2,4,8,9)
def clause : Clause := [[(1,[248]), (-1,[289]), (1,[249]), (-1,[489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (-1,[14, 247]), (1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨4,2,5,6,8⟩
def clause : Clause := [[(-1,[245, 468]), (1,[246, 458]), (1,[248, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(1,[237, 467]), (-1,[247, 367]), (-1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨9,0,3,4,7⟩
def clause : Clause := [[(-1,[39, 479]), (-1,[49, 379]), (1,[79, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (-1,[79, 389]), (1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    signed_clause hs C114.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [C114.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 76, 64], ⟨24, true, (55931/200000)⟩⟩, ⟨.polynomial 1, [75, 73, 42], ⟨15, true, (155223/500000)⟩⟩, ⟨.polynomial 1, [28, 76, 43], ⟨17, false, (356301/1000000)⟩⟩, ⟨.polynomial 2, [67, 65, 50], ⟨245, true, (164411/500000)⟩⟩, ⟨.polynomial 3, [59, 53, 46], ⟨349, true, (446323/1000000)⟩⟩, ⟨.polynomial 4, [57, 55, 42], ⟨139, true, (285181/1000000)⟩⟩, ⟨.polynomial 5, [49, 48, 41], ⟨489, true, (286249/1000000)⟩⟩, ⟨.polynomial 6, [63, 57, 2, 59, 18], ⟨346, true, (89433/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (89433/500000)⟩, ⟨489, true, (286249/1000000)⟩, ⟨139, true, (285181/1000000)⟩, ⟨349, true, (446323/1000000)⟩, ⟨245, true, (164411/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨15, true, (155223/500000)⟩, ⟨24, true, (55931/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [85, 72, 84, 73, 41], ⟨146, true, (49761/250000)⟩⟩, ⟨.polynomial 8, [89, 50, 83, 62, 35], ⟨357, true, (57679/250000)⟩⟩, ⟨.polynomial 9, [88, 51, 84, 58, 36], ⟨457, true, (99779/1000000)⟩⟩, ⟨.polynomial 10, [85, 51, 84, 52, 37], ⟨578, true, (87649/500000)⟩⟩, ⟨.polynomial 11, [83, 5, 81, 56, 39], ⟨189, true, (5169/25000)⟩⟩, ⟨.polynomial 12, [88, 48, 82, 55, 17], ⟨79, true, (9407/62500)⟩⟩, ⟨.polynomial 13, [77, 49, 72, 56, 18], ⟨279, true, (2971/15625)⟩⟩, ⟨.polynomial 14, [67, 90, 65, 92, 9, 91, 46], ⟨169, true, (139249/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (139249/1000000)⟩, ⟨279, true, (2971/15625)⟩, ⟨79, true, (9407/62500)⟩, ⟨189, true, (5169/25000)⟩, ⟨578, true, (87649/500000)⟩, ⟨457, true, (99779/1000000)⟩, ⟨357, true, (57679/250000)⟩, ⟨146, true, (49761/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [51, 94, 9, 90, 58, 89, 40], ⟨478, true, (10883/62500)⟩⟩, ⟨.polynomial 16, [16, 58, 82, 91, 99, 6, 45], ⟨257, true, (72597/500000)⟩⟩, ⟨.polynomial 17, [72, 2, 11, 70, 13, 56, 26], ⟨389, true, (642/3125)⟩⟩, ⟨.polynomial 18, [75, 54, 70, 61, 73, 55, 26], ⟨379, true, (141581/1000000)⟩⟩, ⟨.polynomial 19, [18, 55, 61, 89, 94, 7, 20], ⟨17, true, (18709/125000)⟩⟩, ⟨.polynomial 20, [100, 97, 13], ⟨34, true, (449197/1000000)⟩⟩, ⟨.polynomial 21, [96, 1, 63], ⟨15, true, (41959/125000)⟩⟩, ⟨.polynomial 22, [78, 3, 65], ⟨349, true, (61863/125000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (61863/125000)⟩, ⟨15, true, (41959/125000)⟩, ⟨34, true, (449197/1000000)⟩, ⟨17, true, (18709/125000)⟩, ⟨379, true, (141581/1000000)⟩, ⟨389, true, (642/3125)⟩, ⟨257, true, (72597/500000)⟩, ⟨478, true, (10883/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [14, 4, 63], ⟨359, true, (465297/1000000)⟩⟩, ⟨.polynomial 24, [77, 75, 9], ⟨139, true, (325249/1000000)⟩⟩, ⟨.polynomial 25, [15, 71, 67], ⟨145, true, (285779/1000000)⟩⟩, ⟨.polynomial 26, [10, 69, 62], ⟨489, true, (5627/15625)⟩⟩, ⟨.polynomial 27, [5, 31], ⟨16, true, (181533/1000000)⟩⟩, ⟨.polynomial 28, [1, 34], ⟨468, true, (195629/1000000)⟩⟩, ⟨.polynomial 29, [3, 33], ⟨456, true, (154551/1000000)⟩⟩, ⟨.polynomial 30, [8], ⟨13, true, (41959/125000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (41959/125000)⟩, ⟨456, true, (154551/1000000)⟩, ⟨468, true, (195629/1000000)⟩, ⟨16, true, (181533/1000000)⟩, ⟨489, true, (5627/15625)⟩, ⟨145, true, (285779/1000000)⟩, ⟨139, true, (325249/1000000)⟩, ⟨359, true, (465297/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [5], ⟨134, false, (714221/1000000)⟩⟩, ⟨.polynomial 32, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 26, 110, 113, 11, 87, 7], ⟨156, true, (70607/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 27, 111, 114, 109, 25, 24], ⟨567, true, (22619/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [67, 28, 112, 115, 107, 10, 80], ⟨169, true, (42823/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,1, false⟩, [63, 78, 16, 111, 119, 55], ⟨127, false, (460757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 79, 17, 112, 119, 100, 99], ⟨267, true, (110607/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 80, 18, 113, 17, 96, 95], ⟨347, true, (137729/500000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (137729/500000)⟩, ⟨267, true, (110607/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨169, true, (42823/250000)⟩, ⟨567, true, (22619/200000)⟩, ⟨156, true, (70607/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (714221/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [66, 81, 19, 114, 118, 13], ⟨457, true, (50471/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 80, 27, 115, 40, 37, 104], ⟨247, true, (5546/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 33, 103, 106, 108, 96, 93], ⟨368, true, (115421/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [60, 81, 102, 104, 1, 88, 26], ⟨467, true, (149537/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [61, 82, 103, 105, 107, 88, 16], ⟨469, true, (88891/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [62, 83, 104, 106, 30, 81, 80], ⟨679, true, (105711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 37, 98, 38, 129, 45, 128], ⟨26, true, (14663/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [61, 89, 27, 7, 21, 91], ⟨179, true, (23721/250000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (23721/250000)⟩, ⟨26, true, (14663/125000)⟩, ⟨679, true, (105711/1000000)⟩, ⟨469, true, (88891/250000)⟩, ⟨467, true, (149537/1000000)⟩, ⟨368, true, (115421/1000000)⟩, ⟨247, true, (5546/15625)⟩, ⟨457, true, (50471/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨179, true, (23721/250000)⟩, ⟨26, true, (14663/125000)⟩, ⟨679, true, (105711/1000000)⟩, ⟨469, true, (88891/250000)⟩, ⟨467, true, (149537/1000000)⟩, ⟨368, true, (115421/1000000)⟩, ⟨457, true, (50471/500000)⟩, ⟨347, true, (137729/500000)⟩, ⟨267, true, (110607/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨169, true, (42823/250000)⟩, ⟨567, true, (22619/200000)⟩, ⟨156, true, (70607/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (714221/1000000)⟩, ⟨13, true, (41959/125000)⟩, ⟨456, true, (154551/1000000)⟩, ⟨468, true, (195629/1000000)⟩, ⟨16, true, (181533/1000000)⟩, ⟨489, true, (5627/15625)⟩, ⟨359, true, (465297/1000000)⟩, ⟨349, true, (61863/125000)⟩, ⟨15, true, (41959/125000)⟩, ⟨34, true, (449197/1000000)⟩, ⟨379, true, (141581/1000000)⟩, ⟨389, true, (642/3125)⟩, ⟨257, true, (72597/500000)⟩, ⟨578, true, (87649/500000)⟩, ⟨357, true, (57679/250000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨569, false, (442070259333/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨148, false, (158860253421/250000000000)⟩, ⟨146, false, (197330683651/500000000000)⟩, ⟨456, false, (154394552129/500000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨359, false, (353523/500000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨129, true, (26406189117/200000000000)⟩, ⟨126, true, (780077205527/4000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨234, true, (680777813/3200000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (553243937409/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (15141738779/50000000000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 36, 38, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 89, 90, 92, 93, 94, 98, 99, 100, 101, 102, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 124, 126, 127, 128, 130, 131] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 67, 24, 28, 15, 22, 90], ⟨17, true, (21689/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [42, 11, 74, 76, 79, 22], ⟨346, true, (23401/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 12, 75, 77, 78, 22], ⟨356, true, (199057/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 71, 74, 9, 26, 99, 18], ⟨37, true, (434323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 72, 75, 10, 17, 18], ⟨347, false, (57029/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [41, 5, 74, 76, 19, 46], ⟨137, false, (62789/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [42, 6, 75, 77, 83, 80, 31], ⟨378, true, (164313/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [42, 9, 76, 11, 92, 88, 87], ⟨127, true, (126649/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (126649/500000)⟩, ⟨378, true, (164313/1000000)⟩, ⟨137, false, (62789/125000)⟩, ⟨347, false, (57029/125000)⟩, ⟨37, true, (434323/1000000)⟩, ⟨356, true, (199057/1000000)⟩, ⟨346, true, (23401/125000)⟩, ⟨17, true, (21689/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 1,9, true⟩, [43, 10, 77, 12, 78, 18], ⟨179, true, (97207/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [40, 11, 76, 20, 81, 26, 28], ⟨478, true, (182929/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 75, 77, 37, 7, 15, 83], ⟨367, true, (14/125)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [41, 76, 78, 38, 23, 77, 21], ⟨167, true, (153281/1000000)⟩⟩, ⟨.polynomial 33, [95, 75], ⟨49, true, (459457/1000000)⟩⟩, ⟨.polynomial 34, [21, 15], ⟨249, true, (22599/31250)⟩⟩, ⟨.polynomial 35, [3, 25], ⟨135, true, (146389/200000)⟩⟩, ⟨.polynomial 0, [16, 108, 99], ⟨24, true, (37913/125000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (37913/125000)⟩, ⟨135, true, (146389/200000)⟩, ⟨249, true, (22599/31250)⟩, ⟨49, true, (459457/1000000)⟩, ⟨167, true, (153281/1000000)⟩, ⟨367, true, (14/125)⟩, ⟨478, true, (182929/1000000)⟩, ⟨179, true, (97207/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [111, 109, 14], ⟨34, true, (457539/1000000)⟩⟩, ⟨.polynomial 37, [110, 106, 34], ⟨48, true, (381629/1000000)⟩⟩, ⟨.polynomial 1, [110, 17, 86], ⟨15, true, (44939/125000)⟩⟩, ⟨.polynomial 38, [37, 108, 85], ⟨18, true, (367533/1000000)⟩⟩, ⟨.polynomial 39, [107, 102, 17], ⟨235, true, (42699/100000)⟩⟩, ⟨.polynomial 2, [105, 103, 37], ⟨245, true, (340551/1000000)⟩⟩, ⟨.polynomial 40, [48, 14, 90], ⟨125, true, (122873/250000)⟩⟩, ⟨.polynomial 3, [30, 47, 92], ⟨349, true, (510039/1000000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (510039/1000000)⟩, ⟨125, true, (122873/250000)⟩, ⟨245, true, (340551/1000000)⟩, ⟨235, true, (42699/100000)⟩, ⟨18, true, (367533/1000000)⟩, ⟨15, true, (44939/125000)⟩, ⟨48, true, (381629/1000000)⟩, ⟨34, true, (457539/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [99, 13, 12], ⟨137, true, (358281/1000000)⟩⟩, ⟨.polynomial 42, [100, 30, 91], ⟨138, true, (301421/1000000)⟩⟩, ⟨.polynomial 4, [101, 99, 36], ⟨139, true, (89323/250000)⟩⟩, ⟨.polynomial 43, [33, 98, 95], ⟨145, true, (143471/500000)⟩⟩, ⟨.polynomial 44, [99, 97, 19], ⟨149, true, (283207/1000000)⟩⟩, ⟨.polynomial 5, [19, 98, 94], ⟨489, true, (368929/1000000)⟩⟩, ⟨.polynomial 45, [41, 97, 32], ⟨569, true, (155903/500000)⟩⟩, ⟨.polynomial 46, [15, 111, 128, 17, 81], ⟨29, true, (3477/25000)⟩⟩]
def state9 : List Endpoint := [⟨29, true, (3477/25000)⟩, ⟨569, true, (155903/500000)⟩, ⟨489, true, (368929/1000000)⟩, ⟨149, true, (283207/1000000)⟩, ⟨145, true, (143471/500000)⟩, ⟨139, true, (89323/250000)⟩, ⟨138, true, (301421/1000000)⟩, ⟨137, true, (358281/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [130, 17, 47, 11, 92], ⟨123, true, (49543/200000)⟩⟩, ⟨.polynomial 6, [111, 106, 9, 108, 74], ⟨346, true, (189807/1000000)⟩⟩, ⟨.polynomial 48, [111, 7, 10, 8, 48], ⟨389, true, (130887/500000)⟩⟩, ⟨.polynomial 49, [20, 24, 63, 110, 29], ⟨356, true, (51479/250000)⟩⟩, ⟨.polynomial 50, [124, 6, 22, 113, 80], ⟨248, true, (198261/1000000)⟩⟩, ⟨.polynomial 51, [115, 7, 114, 8, 81], ⟨148, true, (334637/1000000)⟩⟩, ⟨.polynomial 8, [134, 106, 130, 23, 94], ⟨357, true, (29653/125000)⟩⟩, ⟨.polynomial 9, [133, 107, 131, 11, 95], ⟨457, true, (101141/1000000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (101141/1000000)⟩, ⟨357, true, (29653/125000)⟩, ⟨148, true, (334637/1000000)⟩, ⟨248, true, (198261/1000000)⟩, ⟨356, true, (51479/250000)⟩, ⟨389, true, (130887/500000)⟩, ⟨346, true, (189807/1000000)⟩, ⟨123, true, (49543/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨457, true, (101141/1000000)⟩, ⟨357, true, (29653/125000)⟩, ⟨148, true, (334637/1000000)⟩, ⟨248, true, (198261/1000000)⟩, ⟨356, true, (51479/250000)⟩, ⟨389, true, (130887/500000)⟩, ⟨346, true, (189807/1000000)⟩, ⟨123, true, (49543/200000)⟩, ⟨29, true, (3477/25000)⟩, ⟨569, true, (155903/500000)⟩, ⟨489, true, (368929/1000000)⟩, ⟨149, true, (283207/1000000)⟩, ⟨145, true, (143471/500000)⟩, ⟨139, true, (89323/250000)⟩, ⟨138, true, (301421/1000000)⟩, ⟨137, true, (358281/1000000)⟩, ⟨349, true, (510039/1000000)⟩, ⟨125, true, (122873/250000)⟩, ⟨245, true, (340551/1000000)⟩, ⟨18, true, (367533/1000000)⟩, ⟨15, true, (44939/125000)⟩, ⟨48, true, (381629/1000000)⟩, ⟨34, true, (457539/1000000)⟩, ⟨24, true, (37913/125000)⟩, ⟨135, true, (146389/200000)⟩, ⟨249, true, (22599/31250)⟩, ⟨49, true, (459457/1000000)⟩, ⟨367, true, (14/125)⟩, ⟨378, true, (164313/1000000)⟩, ⟨347, false, (57029/125000)⟩, ⟨37, true, (434323/1000000)⟩, ⟨26, true, (14663/125000)⟩, ⟨679, true, (105711/1000000)⟩, ⟨469, true, (88891/250000)⟩, ⟨368, true, (115421/1000000)⟩, ⟨347, true, (137729/500000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨169, true, (42823/250000)⟩, ⟨134, false, (714221/1000000)⟩, ⟨13, true, (41959/125000)⟩, ⟨456, true, (154551/1000000)⟩, ⟨468, true, (195629/1000000)⟩, ⟨359, true, (465297/1000000)⟩, ⟨379, true, (141581/1000000)⟩, ⟨578, true, (87649/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨148, false, (158860253421/250000000000)⟩, ⟨146, false, (197330683651/500000000000)⟩, ⟨456, false, (154394552129/500000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨126, true, (780077205527/4000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (553243937409/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (15141738779/50000000000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 35, 36, 41, 42, 43, 45, 47, 49, 50, 54, 55, 56, 57, 60, 64, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 121, 122, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [39, 12, 20, 89, 57], ⟨14, true, (363683/1000000)⟩⟩, ⟨.polynomial 53, [40, 83, 21, 16, 58], ⟨17, true, (93757/500000)⟩⟩, ⟨.polynomial 54, [96, 84, 19, 86, 57], ⟨127, true, (253787/1000000)⟩⟩, ⟨.polynomial 55, [96, 12, 95, 36, 57], ⟨269, true, (50249/250000)⟩⟩, ⟨.polynomial 56, [19, 87, 47, 88, 33], ⟨179, true, (101893/1000000)⟩⟩, ⟨.polynomial 57, [13, 16, 103, 30, 76], ⟨129, true, (33473/250000)⟩⟩, ⟨.polynomial 58, [31, 38, 2, 89, 56], ⟨279, true, (509/2500)⟩⟩, ⟨.polynomial 15, [86, 109, 17, 107, 90, 106, 75], ⟨478, true, (186731/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (186731/1000000)⟩, ⟨279, true, (509/2500)⟩, ⟨129, true, (33473/250000)⟩, ⟨179, true, (101893/1000000)⟩, ⟨269, true, (50249/250000)⟩, ⟨127, true, (253787/1000000)⟩, ⟨17, true, (93757/500000)⟩, ⟨14, true, (363683/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [98, 6, 20, 38, 97, 108, 65], ⟨47, true, (24313/100000)⟩⟩, ⟨.polynomial 60, [111, 96, 49, 48, 110, 33, 47], ⟨56, true, (12961/62500)⟩⟩, ⟨.polynomial 61, [111, 23, 43, 49, 36, 97, 48], ⟨69, true, (273459/1000000)⟩⟩, ⟨.polynomial 62, [104, 25, 52, 18, 14, 98, 49], ⟨268, true, (66457/500000)⟩⟩, ⟨.polynomial 63, [30, 98, 104, 28, 105, 54, 77], ⟨456, true, (86541/500000)⟩⟩, ⟨.polynomial 64, [37, 114, 33, 19, 52, 0, 87], ⟨146, true, (56951/250000)⟩⟩, ⟨.polynomial 16, [37, 96, 108, 114, 119, 14, 86], ⟨257, true, (74427/500000)⟩⟩, ⟨.polynomial 65, [105, 95, 27, 49, 39, 56, 53], ⟨568, true, (33243/125000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (33243/125000)⟩, ⟨257, true, (74427/500000)⟩, ⟨146, true, (56951/250000)⟩, ⟨456, true, (86541/500000)⟩, ⟨268, true, (66457/500000)⟩, ⟨69, true, (273459/1000000)⟩, ⟨56, true, (12961/62500)⟩, ⟨47, true, (24313/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [18, 102, 30, 49, 104, 53, 54], ⟨689, true, (43187/200000)⟩⟩, ⟨.polynomial 67, [106, 96, 28, 45, 30, 9, 75], ⟨178, true, (229387/1000000)⟩⟩, ⟨.polynomial 68, [40, 13, 17, 61, 57, 101, 56], ⟨79, true, (7243/40000)⟩⟩, ⟨.polynomial 18, [108, 98, 33, 102, 107, 14, 71], ⟨379, true, (36541/250000)⟩⟩, ⟨.polynomial 20, [123, 121, 26], ⟨34, true, (230069/500000)⟩⟩, ⟨.polynomial 69, [12, 2, 104], ⟨49, true, (103441/200000)⟩⟩, ⟨.polynomial 21, [122, 20, 104], ⟨15, true, (186757/500000)⟩⟩, ⟨.polynomial 70, [13, 120, 7], ⟨58, true, (7079/12500)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (7079/12500)⟩, ⟨15, true, (186757/500000)⟩, ⟨49, true, (103441/200000)⟩, ⟨34, true, (230069/500000)⟩, ⟨379, true, (36541/250000)⟩, ⟨79, true, (7243/40000)⟩, ⟨178, true, (229387/1000000)⟩, ⟨689, true, (43187/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨58, true, (7079/12500)⟩, ⟨15, true, (186757/500000)⟩, ⟨49, true, (103441/200000)⟩, ⟨34, true, (230069/500000)⟩, ⟨379, true, (36541/250000)⟩, ⟨79, true, (7243/40000)⟩, ⟨178, true, (229387/1000000)⟩, ⟨689, true, (43187/200000)⟩, ⟨568, true, (33243/125000)⟩, ⟨257, true, (74427/500000)⟩, ⟨146, true, (56951/250000)⟩, ⟨456, true, (86541/500000)⟩, ⟨268, true, (66457/500000)⟩, ⟨69, true, (273459/1000000)⟩, ⟨478, true, (186731/1000000)⟩, ⟨279, true, (509/2500)⟩, ⟨129, true, (33473/250000)⟩, ⟨179, true, (101893/1000000)⟩, ⟨127, true, (253787/1000000)⟩, ⟨17, true, (93757/500000)⟩, ⟨457, true, (101141/1000000)⟩, ⟨357, true, (29653/125000)⟩, ⟨356, true, (51479/250000)⟩, ⟨389, true, (130887/500000)⟩, ⟨346, true, (189807/1000000)⟩, ⟨139, true, (89323/250000)⟩, ⟨138, true, (301421/1000000)⟩, ⟨137, true, (358281/1000000)⟩, ⟨18, true, (367533/1000000)⟩, ⟨48, true, (381629/1000000)⟩, ⟨24, true, (37913/125000)⟩, ⟨135, true, (146389/200000)⟩, ⟨249, true, (22599/31250)⟩, ⟨367, true, (14/125)⟩, ⟨26, true, (14663/125000)⟩, ⟨347, true, (137729/500000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨134, false, (714221/1000000)⟩, ⟨578, true, (87649/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨146, false, (197330683651/500000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨126, true, (780077205527/4000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (15141738779/50000000000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 24, 25, 28, 29, 30, 37, 38, 39, 43, 45, 47, 48, 49, 51, 55, 59, 60, 62, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [89, 13, 7], ⟨89, true, (291197/500000)⟩⟩, ⟨.polynomial 72, [86, 85, 12], ⟨245, true, (179541/500000)⟩⟩, ⟨.polynomial 73, [39, 53, 28], ⟨148, false, (316983/500000)⟩⟩, ⟨.polynomial 22, [38, 7, 78], ⟨349, true, (257311/500000)⟩⟩, ⟨.polynomial 23, [25, 8, 77], ⟨359, true, (119097/250000)⟩⟩, ⟨.polynomial 25, [25, 81, 79], ⟨145, true, (287141/1000000)⟩⟩, ⟨.polynomial 74, [82, 81, 23], ⟨149, true, (287893/1000000)⟩⟩, ⟨.polynomial 26, [21, 82, 78], ⟨489, true, (372731/1000000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (372731/1000000)⟩, ⟨149, true, (287893/1000000)⟩, ⟨145, true, (287141/1000000)⟩, ⟨359, true, (119097/250000)⟩, ⟨349, true, (257311/500000)⟩, ⟨148, false, (316983/500000)⟩, ⟨245, true, (179541/500000)⟩, ⟨89, true, (291197/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [82, 46, 14], ⟨158, true, (99537/200000)⟩⟩, ⟨.polynomial 76, [38, 78], ⟨248, true, (218929/1000000)⟩⟩, ⟨.polynomial 28, [2, 54], ⟨468, true, (8099/40000)⟩⟩, ⟨.polynomial 30, [12], ⟨13, true, (186757/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨134, false, (712859/1000000)⟩⟩, ⟨.polynomial 32, [44], ⟨345, false, (53611/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 38, 106, 108, 15, 45, 8], ⟨156, true, (46249/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 39, 107, 109, 106, 36, 35], ⟨567, true, (114309/1000000)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (114309/1000000)⟩, ⟨156, true, (46249/125000)⟩, ⟨345, false, (53611/200000)⟩, ⟨134, false, (712859/1000000)⟩, ⟨13, true, (186757/500000)⟩, ⟨468, true, (8099/40000)⟩, ⟨248, true, (218929/1000000)⟩, ⟨158, true, (99537/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 40, 108, 110, 35, 43, 92], ⟨167, true, (154119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [84, 41, 109, 111, 107, 42, 10], ⟨169, true, (177829/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [80, 92, 37, 109, 52, 102, 101], ⟨267, true, (114663/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [81, 93, 38, 110, 22, 101, 100], ⟨347, true, (138667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [82, 94, 39, 111, 8, 69], ⟨137, false, (496641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [83, 95, 40, 112, 21, 12], ⟨578, true, (182467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [82, 95, 27, 113, 52, 20, 54], ⟨247, true, (383859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 33, 106, 108, 110, 103, 49], ⟨368, true, (29531/250000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (29531/250000)⟩, ⟨247, true, (383859/1000000)⟩, ⟨578, true, (182467/1000000)⟩, ⟨137, false, (496641/1000000)⟩, ⟨347, true, (138667/500000)⟩, ⟨267, true, (114663/1000000)⟩, ⟨169, true, (177829/1000000)⟩, ⟨167, true, (154119/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [79, 99, 39, 1, 79], ⟨279, false, (47099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [80, 100, 40, 2, 15, 17], ⟨478, true, (38291/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [80, 100, 44, 35, 24, 20], ⟨457, true, (20987/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [80, 99, 39, 110, 4, 103, 1], ⟨467, true, (6323/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 100, 40, 111, 60, 21, 20], ⟨469, true, (5752/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 101, 41, 112, 44, 46, 100], ⟨679, true, (21827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 40, 109, 54, 127, 60, 126], ⟨26, true, (30109/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [81, 106, 35, 11, 56, 24], ⟨179, true, (20489/200000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (20489/200000)⟩, ⟨26, true, (30109/250000)⟩, ⟨679, true, (21827/200000)⟩, ⟨469, true, (5752/15625)⟩, ⟨467, true, (6323/40000)⟩, ⟨457, true, (20987/200000)⟩, ⟨478, true, (38291/200000)⟩, ⟨279, false, (47099/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, true⟩, [81, 17, 111, 54, 18, 19], ⟨346, false, (88831/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [82, 18, 112, 55, 19, 80], ⟨456, false, (301317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 108, 61, 55, 22, 35], ⟨17, true, (49379/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 18, 68, 114, 66, 56], ⟨356, true, (104743/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [84, 18, 114, 115, 117, 32], ⟨346, true, (95297/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 111, 113, 10, 40, 132, 25], ⟨37, true, (114321/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [85, 112, 114, 11, 24, 25], ⟨347, false, (223387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [86, 113, 115, 12, 28, 47, 111], ⟨678, true, (157913/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (157913/1000000)⟩, ⟨347, false, (223387/500000)⟩, ⟨37, true, (114321/250000)⟩, ⟨346, true, (95297/500000)⟩, ⟨356, true, (104743/500000)⟩, ⟨17, true, (49379/250000)⟩, ⟨456, false, (301317/1000000)⟩, ⟨346, false, (88831/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [85, 8, 115, 116, 69, 68, 39], ⟨78, true, (84517/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [86, 9, 116, 117, 121, 67, 64], ⟨378, true, (45783/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [86, 12, 117, 14, 128, 125, 58], ⟨127, true, (64469/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 1,9, true⟩, [87, 13, 118, 15, 36, 25], ⟨179, true, (102629/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 115, 117, 22, 75, 70, 69], ⟨137, true, (381303/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 116, 118, 23, 9, 21, 123], ⟨367, true, (56971/500000)⟩⟩, ⟨.polynomial 34, [27, 16], ⟨249, true, (91331/125000)⟩⟩, ⟨.polynomial 35, [1, 31], ⟨135, true, (735101/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, true, (735101/1000000)⟩, ⟨249, true, (91331/125000)⟩, ⟨367, true, (56971/500000)⟩, ⟨137, true, (381303/1000000)⟩, ⟨179, true, (102629/1000000)⟩, ⟨127, true, (64469/250000)⟩, ⟨378, true, (45783/250000)⟩, ⟨78, true, (84517/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨135, true, (735101/1000000)⟩, ⟨249, true, (91331/125000)⟩, ⟨367, true, (56971/500000)⟩, ⟨137, true, (381303/1000000)⟩, ⟨179, true, (102629/1000000)⟩, ⟨127, true, (64469/250000)⟩, ⟨378, true, (45783/250000)⟩, ⟨78, true, (84517/200000)⟩, ⟨678, true, (157913/1000000)⟩, ⟨347, false, (223387/500000)⟩, ⟨37, true, (114321/250000)⟩, ⟨346, true, (95297/500000)⟩, ⟨356, true, (104743/500000)⟩, ⟨17, true, (49379/250000)⟩, ⟨456, false, (301317/1000000)⟩, ⟨346, false, (88831/250000)⟩, ⟨26, true, (30109/250000)⟩, ⟨679, true, (21827/200000)⟩, ⟨469, true, (5752/15625)⟩, ⟨467, true, (6323/40000)⟩, ⟨457, true, (20987/200000)⟩, ⟨279, false, (47099/125000)⟩, ⟨368, true, (29531/250000)⟩, ⟨247, true, (383859/1000000)⟩, ⟨578, true, (182467/1000000)⟩, ⟨137, false, (496641/1000000)⟩, ⟨347, true, (138667/500000)⟩, ⟨267, true, (114663/1000000)⟩, ⟨169, true, (177829/1000000)⟩, ⟨567, true, (114309/1000000)⟩, ⟨134, false, (712859/1000000)⟩, ⟨13, true, (186757/500000)⟩, ⟨468, true, (8099/40000)⟩, ⟨248, true, (218929/1000000)⟩, ⟨359, true, (119097/250000)⟩, ⟨148, false, (316983/500000)⟩, ⟨245, true, (179541/500000)⟩, ⟨58, true, (7079/12500)⟩, ⟨49, true, (103441/200000)⟩, ⟨379, true, (36541/250000)⟩, ⟨178, true, (229387/1000000)⟩, ⟨257, true, (74427/500000)⟩, ⟨456, true, (86541/500000)⟩, ⟨268, true, (66457/500000)⟩, ⟨129, true, (33473/250000)⟩, ⟨357, true, (29653/125000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨146, false, (197330683651/500000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (15141738779/50000000000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 43, 45, 46, 48, 50, 52, 54, 57, 59, 60, 64, 69, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [16, 99, 92], ⟨24, true, (76609/250000)⟩⟩, ⟨.polynomial 36, [102, 100, 12], ⟨34, true, (18437/40000)⟩⟩, ⟨.polynomial 37, [101, 98, 34], ⟨48, true, (15539/40000)⟩⟩, ⟨.polynomial 1, [101, 16, 85], ⟨15, true, (95879/250000)⟩⟩, ⟨.polynomial 39, [99, 95, 16], ⟨235, true, (437419/1000000)⟩⟩, ⟨.polynomial 40, [46, 10, 87], ⟨125, true, (49973/100000)⟩⟩, ⟨.polynomial 77, [33, 49, 14], ⟨278, true, (40549/100000)⟩⟩, ⟨.polynomial 3, [33, 46, 90], ⟨349, true, (258249/500000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (258249/500000)⟩, ⟨278, true, (40549/100000)⟩, ⟨125, true, (49973/100000)⟩, ⟨235, true, (437419/1000000)⟩, ⟨15, true, (95879/250000)⟩, ⟨48, true, (15539/40000)⟩, ⟨34, true, (18437/40000)⟩, ⟨24, true, (76609/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 42, [95, 30, 88], ⟨138, true, (76031/250000)⟩⟩, ⟨.polynomial 4, [96, 95, 37], ⟨139, true, (363829/1000000)⟩⟩, ⟨.polynomial 43, [30, 94, 92], ⟨145, true, (58187/200000)⟩⟩, ⟨.polynomial 44, [95, 94, 15], ⟨149, true, (288629/1000000)⟩⟩, ⟨.polynomial 78, [94, 36, 52], ⟨158, true, (252427/500000)⟩⟩, ⟨.polynomial 45, [42, 94, 30], ⟨569, true, (79111/250000)⟩⟩, ⟨.polynomial 46, [13, 58, 117, 15, 78], ⟨29, true, (141257/1000000)⟩⟩, ⟨.polynomial 47, [119, 15, 46, 10, 89], ⟨123, true, (135779/500000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (135779/500000)⟩, ⟨29, true, (141257/1000000)⟩, ⟨569, true, (79111/250000)⟩, ⟨158, true, (252427/500000)⟩, ⟨149, true, (288629/1000000)⟩, ⟨145, true, (58187/200000)⟩, ⟨139, true, (363829/1000000)⟩, ⟨138, true, (76031/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [105, 102, 8, 103, 72], ⟨346, true, (47729/250000)⟩⟩, ⟨.polynomial 48, [105, 7, 9, 8, 47], ⟨389, true, (33477/125000)⟩⟩, ⟨.polynomial 49, [18, 20, 63, 105, 43], ⟨356, true, (13317/62500)⟩⟩, ⟨.polynomial 8, [121, 101, 117, 19, 89], ⟨357, true, (47553/200000)⟩⟩, ⟨.polynomial 10, [118, 7, 57, 102, 90], ⟨578, true, (183697/1000000)⟩⟩, ⟨.polynomial 52, [52, 10, 17, 110, 78], ⟨14, true, (394901/1000000)⟩⟩, ⟨.polynomial 53, [53, 104, 18, 25, 79], ⟨17, true, (212061/1000000)⟩⟩, ⟨.polynomial 55, [115, 9, 114, 41, 37], ⟨269, true, (211289/1000000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (211289/1000000)⟩, ⟨17, true, (212061/1000000)⟩, ⟨14, true, (394901/1000000)⟩, ⟨578, true, (183697/1000000)⟩, ⟨357, true, (47553/200000)⟩, ⟨356, true, (13317/62500)⟩, ⟨389, true, (33477/125000)⟩, ⟨346, true, (47729/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 79, [47, 106, 65, 108, 70], ⟨457, true, (107523/1000000)⟩⟩, ⟨.polynomial 80, [48, 104, 18, 108, 46], ⟨478, true, (194827/1000000)⟩⟩, ⟨.polynomial 56, [29, 109, 65, 110, 35], ⟨179, true, (27449/250000)⟩⟩, ⟨.polynomial 57, [12, 15, 124, 28, 98], ⟨129, true, (136501/1000000)⟩⟩, ⟨.polynomial 58, [29, 45, 4, 111, 80], ⟨279, true, (42539/200000)⟩⟩, ⟨.polynomial 59, [119, 6, 18, 39, 118, 127, 86], ⟨47, true, (257207/1000000)⟩⟩, ⟨.polynomial 81, [30, 46, 26, 125, 61, 121, 104], ⟨126, true, (51271/250000)⟩⟩, ⟨.polynomial 82, [30, 118, 123, 62, 130, 15, 61], ⟨26, true, (62067/500000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (62067/500000)⟩, ⟨126, true, (51271/250000)⟩, ⟨47, true, (257207/1000000)⟩, ⟨279, true, (42539/200000)⟩, ⟨129, true, (136501/1000000)⟩, ⟨179, true, (27449/250000)⟩, ⟨478, true, (194827/1000000)⟩, ⟨457, true, (107523/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [132, 119, 74, 63, 131, 32, 62], ⟨56, true, (113049/500000)⟩⟩, ⟨.polynomial 83, [132, 36, 52, 64, 3, 120, 63], ⟨67, true, (83063/500000)⟩⟩, ⟨.polynomial 61, [133, 24, 52, 65, 72, 121, 64], ⟨69, true, (153913/500000)⟩⟩, ⟨.polynomial 62, [127, 26, 67, 19, 68, 122, 65], ⟨268, true, (145369/1000000)⟩⟩, ⟨.polynomial 63, [72, 122, 127, 28, 128, 70, 101], ⟨456, true, (44457/250000)⟩⟩, ⟨.polynomial 84, [31, 136, 33, 129, 140, 0, 91], ⟨25, true, (62509/250000)⟩⟩, ⟨.polynomial 64, [38, 137, 34, 21, 69, 1, 112], ⟨146, true, (121869/500000)⟩⟩, ⟨.polynomial 16, [38, 121, 132, 137, 142, 14, 111], ⟨257, true, (75123/500000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (75123/500000)⟩, ⟨146, true, (121869/500000)⟩, ⟨25, true, (62509/250000)⟩, ⟨456, true, (44457/250000)⟩, ⟨268, true, (145369/1000000)⟩, ⟨69, true, (153913/500000)⟩, ⟨67, true, (83063/500000)⟩, ⟨56, true, (113049/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨257, true, (75123/500000)⟩, ⟨146, true, (121869/500000)⟩, ⟨25, true, (62509/250000)⟩, ⟨456, true, (44457/250000)⟩, ⟨268, true, (145369/1000000)⟩, ⟨69, true, (153913/500000)⟩, ⟨67, true, (83063/500000)⟩, ⟨56, true, (113049/500000)⟩, ⟨26, true, (62067/500000)⟩, ⟨126, true, (51271/250000)⟩, ⟨47, true, (257207/1000000)⟩, ⟨279, true, (42539/200000)⟩, ⟨129, true, (136501/1000000)⟩, ⟨179, true, (27449/250000)⟩, ⟨478, true, (194827/1000000)⟩, ⟨457, true, (107523/1000000)⟩, ⟨17, true, (212061/1000000)⟩, ⟨14, true, (394901/1000000)⟩, ⟨578, true, (183697/1000000)⟩, ⟨357, true, (47553/200000)⟩, ⟨356, true, (13317/62500)⟩, ⟨389, true, (33477/125000)⟩, ⟨346, true, (47729/250000)⟩, ⟨149, true, (288629/1000000)⟩, ⟨145, true, (58187/200000)⟩, ⟨139, true, (363829/1000000)⟩, ⟨138, true, (76031/250000)⟩, ⟨48, true, (15539/40000)⟩, ⟨34, true, (18437/40000)⟩, ⟨135, true, (735101/1000000)⟩, ⟨249, true, (91331/125000)⟩, ⟨367, true, (56971/500000)⟩, ⟨137, true, (381303/1000000)⟩, ⟨378, true, (45783/250000)⟩, ⟨78, true, (84517/200000)⟩, ⟨346, false, (88831/250000)⟩, ⟨469, true, (5752/15625)⟩, ⟨368, true, (29531/250000)⟩, ⟨347, true, (138667/500000)⟩, ⟨134, false, (712859/1000000)⟩, ⟨13, true, (186757/500000)⟩, ⟨468, true, (8099/40000)⟩, ⟨148, false, (316983/500000)⟩, ⟨379, true, (36541/250000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨349, false, (2297187707/3125000000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (177331758993/1000000000000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 37, 38, 40, 41, 42, 43, 46, 47, 55, 58, 62, 66, 70, 71, 72, 75, 79, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [87, 77, 24, 37, 29, 41, 39], ⟨568, true, (276127/1000000)⟩⟩, ⟨.polynomial 67, [87, 77, 24, 34, 26, 15, 56], ⟨178, true, (30457/125000)⟩⟩, ⟨.polynomial 68, [30, 15, 19, 45, 42, 82, 41], ⟨79, true, (200691/1000000)⟩⟩, ⟨.polynomial 18, [89, 79, 29, 83, 88, 16, 45], ⟨379, true, (7403/50000)⟩⟩, ⟨.polynomial 85, [12, 100, 93], ⟨24, true, (155067/500000)⟩⟩, ⟨.polynomial 20, [102, 101, 27], ⟨34, true, (461247/1000000)⟩⟩, ⟨.polynomial 86, [103, 12, 37], ⟨37, true, (457399/1000000)⟩⟩, ⟨.polynomial 69, [17, 4, 87], ⟨49, true, (275449/500000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (275449/500000)⟩, ⟨37, true, (457399/1000000)⟩, ⟨34, true, (461247/1000000)⟩, ⟨24, true, (155067/500000)⟩, ⟨379, true, (7403/50000)⟩, ⟨79, true, (200691/1000000)⟩, ⟨178, true, (30457/125000)⟩, ⟨568, true, (276127/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [103, 24, 87], ⟨15, true, (398061/1000000)⟩⟩, ⟨.polynomial 70, [16, 102, 8], ⟨58, true, (23809/40000)⟩⟩, ⟨.polynomial 87, [105, 7, 88], ⟨59, true, (386691/1000000)⟩⟩, ⟨.polynomial 72, [100, 99, 14], ⟨245, true, (90957/250000)⟩⟩, ⟨.polynomial 73, [51, 68, 38], ⟨148, false, (629901/1000000)⟩⟩, ⟨.polynomial 88, [48, 96, 63], ⟨349, false, (729609/1000000)⟩⟩, ⟨.polynomial 22, [52, 10, 94], ⟨349, true, (259197/500000)⟩⟩, ⟨.polynomial 23, [34, 11, 93], ⟨359, true, (19153/40000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (19153/40000)⟩, ⟨349, true, (259197/500000)⟩, ⟨349, false, (729609/1000000)⟩, ⟨148, false, (629901/1000000)⟩, ⟨245, true, (90957/250000)⟩, ⟨59, true, (386691/1000000)⟩, ⟨58, true, (23809/40000)⟩, ⟨15, true, (398061/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [31, 97, 95], ⟨145, true, (293523/1000000)⟩⟩, ⟨.polynomial 74, [98, 97, 30], ⟨149, true, (73949/250000)⟩⟩, ⟨.polynomial 26, [32, 98, 94], ⟨489, true, (380827/1000000)⟩⟩, ⟨.polynomial 75, [98, 37, 17], ⟨158, true, (520353/1000000)⟩⟩, ⟨.polynomial 76, [47, 94], ⟨248, true, (222857/1000000)⟩⟩, ⟨.polynomial 28, [2, 71], ⟨468, true, (206873/1000000)⟩⟩, ⟨.polynomial 30, [13], ⟨13, true, (398061/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨134, false, (706477/1000000)⟩⟩]
def state27 : List Endpoint := [⟨134, false, (706477/1000000)⟩, ⟨13, true, (398061/1000000)⟩, ⟨468, true, (206873/1000000)⟩, ⟨248, true, (222857/1000000)⟩, ⟨158, true, (520353/1000000)⟩, ⟨489, true, (380827/1000000)⟩, ⟨149, true, (73949/250000)⟩, ⟨145, true, (293523/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [53], ⟨345, false, (264899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [97, 47, 121, 122, 16, 54, 8], ⟨156, true, (76211/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [98, 48, 122, 123, 121, 45, 41], ⟨567, true, (23201/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [99, 49, 123, 124, 43, 59, 108], ⟨167, true, (164063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [100, 50, 124, 125, 122, 53, 10], ⟨169, true, (180711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [99, 112, 34, 126, 63, 62, 105], ⟨678, true, (6697/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [97, 109, 46, 125, 38, 118, 39], ⟨267, true, (2939/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [98, 110, 47, 126, 25, 118, 117], ⟨347, true, (11101/40000)⟩⟩]
def state28 : List Endpoint := [⟨347, true, (11101/40000)⟩, ⟨267, true, (2939/25000)⟩, ⟨678, true, (6697/40000)⟩, ⟨169, true, (180711/1000000)⟩, ⟨167, true, (164063/1000000)⟩, ⟨567, true, (23201/200000)⟩, ⟨156, true, (76211/200000)⟩, ⟨345, false, (264899/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [99, 111, 48, 127, 9, 86], ⟨137, false, (492431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [100, 112, 49, 128, 23, 13], ⟨578, true, (11957/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [99, 112, 31, 129, 29, 22, 64], ⟨247, true, (48987/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [100, 113, 32, 130, 131, 38, 71], ⟨467, true, (81421/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [97, 37, 45, 125, 127, 121, 62], ⟨368, true, (118449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [97, 117, 48, 2, 97], ⟨279, false, (73751/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [98, 118, 49, 3, 17, 19], ⟨478, true, (199109/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [97, 116, 43, 48, 69, 21, 20], ⟨469, true, (377233/1000000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (377233/1000000)⟩, ⟨478, true, (199109/1000000)⟩, ⟨279, false, (73751/200000)⟩, ⟨368, true, (118449/1000000)⟩, ⟨467, true, (81421/500000)⟩, ⟨247, true, (48987/125000)⟩, ⟨578, true, (11957/62500)⟩, ⟨137, false, (492431/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [98, 117, 44, 49, 51, 53, 116], ⟨679, true, (112097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, true⟩, [95, 15, 125, 61, 16, 17], ⟨346, false, (171451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [96, 16, 126, 62, 17, 94], ⟨456, false, (298137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [97, 122, 75, 62, 20, 34], ⟨17, true, (44247/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [98, 123, 76, 63, 19, 20], ⟨347, false, (108047/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 17, 76, 129, 22, 38], ⟨36, true, (178489/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 18, 77, 130, 75, 65], ⟨356, true, (53749/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 19, 78, 131, 23, 128], ⟨146, false, (19601/50000)⟩⟩]
def state30 : List Endpoint := [⟨146, false, (19601/50000)⟩, ⟨356, true, (53749/250000)⟩, ⟨36, true, (178489/1000000)⟩, ⟨347, false, (108047/250000)⟩, ⟨17, true, (44247/200000)⟩, ⟨456, false, (298137/1000000)⟩, ⟨346, false, (171451/500000)⟩, ⟨679, true, (112097/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨146, false, (19601/50000)⟩, ⟨356, true, (53749/250000)⟩, ⟨36, true, (178489/1000000)⟩, ⟨347, false, (108047/250000)⟩, ⟨17, true, (44247/200000)⟩, ⟨456, false, (298137/1000000)⟩, ⟨346, false, (171451/500000)⟩, ⟨679, true, (112097/1000000)⟩, ⟨469, true, (377233/1000000)⟩, ⟨478, true, (199109/1000000)⟩, ⟨279, false, (73751/200000)⟩, ⟨368, true, (118449/1000000)⟩, ⟨467, true, (81421/500000)⟩, ⟨247, true, (48987/125000)⟩, ⟨578, true, (11957/62500)⟩, ⟨137, false, (492431/1000000)⟩, ⟨347, true, (11101/40000)⟩, ⟨267, true, (2939/25000)⟩, ⟨678, true, (6697/40000)⟩, ⟨169, true, (180711/1000000)⟩, ⟨167, true, (164063/1000000)⟩, ⟨567, true, (23201/200000)⟩, ⟨134, false, (706477/1000000)⟩, ⟨13, true, (398061/1000000)⟩, ⟨468, true, (206873/1000000)⟩, ⟨248, true, (222857/1000000)⟩, ⟨149, true, (73949/250000)⟩, ⟨145, true, (293523/1000000)⟩, ⟨359, true, (19153/40000)⟩, ⟨349, true, (259197/500000)⟩, ⟨349, false, (729609/1000000)⟩, ⟨148, false, (629901/1000000)⟩, ⟨245, true, (90957/250000)⟩, ⟨59, true, (386691/1000000)⟩, ⟨58, true, (23809/40000)⟩, ⟨49, true, (275449/500000)⟩, ⟨34, true, (461247/1000000)⟩, ⟨24, true, (155067/500000)⟩, ⟨379, true, (7403/50000)⟩, ⟨178, true, (30457/125000)⟩, ⟨257, true, (75123/500000)⟩, ⟨25, true, (62509/250000)⟩, ⟨456, true, (44457/250000)⟩, ⟨268, true, (145369/1000000)⟩, ⟨56, true, (113049/500000)⟩, ⟨26, true, (62067/500000)⟩, ⟨126, true, (51271/250000)⟩, ⟨129, true, (136501/1000000)⟩, ⟨179, true, (27449/250000)⟩, ⟨457, true, (107523/1000000)⟩, ⟨357, true, (47553/200000)⟩, ⟨389, true, (33477/125000)⟩, ⟨139, true, (363829/1000000)⟩, ⟨138, true, (76031/250000)⟩, ⟨135, true, (735101/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨139, false, (4332996607/8000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (107946417051/800000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 46, 48, 50, 51, 52, 55, 56, 57, 60, 61, 63, 67, 69, 73, 74, 77, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147, 148] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [64, 19, 93, 94, 96, 29], ⟨346, true, (191241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 90, 92, 50, 37, 108, 24], ⟨37, true, (235401/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [64, 50, 92, 93, 97, 55, 53], ⟨378, true, (92611/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [64, 10, 93, 15, 103, 49, 50], ⟨127, true, (132189/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [63, 24, 25, 93, 31, 46], ⟨457, true, (10769/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 91, 93, 19, 59, 58, 57], ⟨137, true, (15441/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 92, 94, 20, 7, 17, 99], ⟨367, true, (22961/200000)⟩⟩, ⟨.polynomial 34, [24, 14], ⟨249, true, (736507/1000000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (736507/1000000)⟩, ⟨367, true, (22961/200000)⟩, ⟨137, true, (15441/40000)⟩, ⟨457, true, (10769/100000)⟩, ⟨127, true, (132189/500000)⟩, ⟨378, true, (92611/500000)⟩, ⟨37, true, (235401/500000)⟩, ⟨346, true, (191241/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [1, 29], ⟨135, true, (36883/50000)⟩⟩, ⟨.polynomial 36, [11, 115, 8], ⟨34, true, (46273/100000)⟩⟩, ⟨.polynomial 37, [116, 113, 34], ⟨48, true, (392873/1000000)⟩⟩, ⟨.polynomial 1, [116, 15, 100], ⟨15, true, (81447/200000)⟩⟩, ⟨.polynomial 39, [114, 110, 13], ⟨235, true, (442929/1000000)⟩⟩, ⟨.polynomial 89, [115, 30, 6], ⟨237, true, (183649/500000)⟩⟩, ⟨.polynomial 40, [54, 10, 103], ⟨125, true, (63453/125000)⟩⟩, ⟨.polynomial 77, [32, 58, 33], ⟨278, true, (215177/500000)⟩⟩]
def state32 : List Endpoint := [⟨278, true, (215177/500000)⟩, ⟨125, true, (63453/125000)⟩, ⟨237, true, (183649/500000)⟩, ⟨235, true, (442929/1000000)⟩, ⟨15, true, (81447/200000)⟩, ⟨48, true, (392873/1000000)⟩, ⟨34, true, (46273/100000)⟩, ⟨135, true, (36883/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 3, [32, 54, 106], ⟨349, true, (103717/200000)⟩⟩, ⟨.polynomial 42, [111, 28, 104], ⟨138, true, (304449/1000000)⟩⟩, ⟨.polynomial 4, [112, 111, 37], ⟨139, true, (366711/1000000)⟩⟩, ⟨.polynomial 43, [14, 110, 108], ⟨145, true, (29369/100000)⟩⟩, ⟨.polynomial 5, [29, 110, 106], ⟨489, true, (385109/1000000)⟩⟩, ⟨.polynomial 78, [110, 35, 60], ⟨158, true, (16499/31250)⟩⟩, ⟨.polynomial 45, [43, 110, 29], ⟨569, true, (160551/500000)⟩⟩, ⟨.polynomial 90, [37, 111, 109], ⟨589, true, (11791/31250)⟩⟩]
def state33 : List Endpoint := [⟨589, true, (11791/31250)⟩, ⟨569, true, (160551/500000)⟩, ⟨158, true, (16499/31250)⟩, ⟨489, true, (385109/1000000)⟩, ⟨145, true, (29369/100000)⟩, ⟨139, true, (366711/1000000)⟩, ⟨138, true, (304449/1000000)⟩, ⟨349, true, (103717/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [61, 71, 132, 16, 95], ⟨29, true, (143653/1000000)⟩⟩, ⟨.polynomial 47, [134, 16, 48, 12, 106], ⟨123, true, (286989/1000000)⟩⟩, ⟨.polynomial 91, [49, 19, 24, 120, 41], ⟨36, true, (90859/500000)⟩⟩, ⟨.polynomial 92, [1, 20, 13, 121, 42], ⟨236, true, (5451/40000)⟩⟩, ⟨.polynomial 48, [123, 9, 11, 10, 50], ⟨389, true, (33969/125000)⟩⟩, ⟨.polynomial 49, [20, 22, 79, 123, 44], ⟨356, true, (216881/1000000)⟩⟩, ⟨.polynomial 93, [130, 9, 55, 56, 100], ⟨148, true, (70723/200000)⟩⟩, ⟨.polynomial 94, [72, 11, 19, 63, 100], ⟨45, true, (152707/500000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (152707/500000)⟩, ⟨148, true, (70723/200000)⟩, ⟨356, true, (216881/1000000)⟩, ⟨389, true, (33969/125000)⟩, ⟨236, true, (5451/40000)⟩, ⟨36, true, (90859/500000)⟩, ⟨123, true, (286989/1000000)⟩, ⟨29, true, (143653/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (152707/500000)⟩, ⟨148, true, (70723/200000)⟩, ⟨356, true, (216881/1000000)⟩, ⟨389, true, (33969/125000)⟩, ⟨236, true, (5451/40000)⟩, ⟨36, true, (90859/500000)⟩, ⟨123, true, (286989/1000000)⟩, ⟨29, true, (143653/1000000)⟩, ⟨589, true, (11791/31250)⟩, ⟨569, true, (160551/500000)⟩, ⟨158, true, (16499/31250)⟩, ⟨489, true, (385109/1000000)⟩, ⟨145, true, (29369/100000)⟩, ⟨139, true, (366711/1000000)⟩, ⟨138, true, (304449/1000000)⟩, ⟨349, true, (103717/200000)⟩, ⟨278, true, (215177/500000)⟩, ⟨125, true, (63453/125000)⟩, ⟨15, true, (81447/200000)⟩, ⟨48, true, (392873/1000000)⟩, ⟨34, true, (46273/100000)⟩, ⟨135, true, (36883/50000)⟩, ⟨249, true, (736507/1000000)⟩, ⟨367, true, (22961/200000)⟩, ⟨137, true, (15441/40000)⟩, ⟨378, true, (92611/500000)⟩, ⟨37, true, (235401/500000)⟩, ⟨146, false, (19601/50000)⟩, ⟨347, false, (108047/250000)⟩, ⟨456, false, (298137/1000000)⟩, ⟨346, false, (171451/500000)⟩, ⟨679, true, (112097/1000000)⟩, ⟨469, true, (377233/1000000)⟩, ⟨279, false, (73751/200000)⟩, ⟨368, true, (118449/1000000)⟩, ⟨467, true, (81421/500000)⟩, ⟨247, true, (48987/125000)⟩, ⟨267, true, (2939/25000)⟩, ⟨134, false, (706477/1000000)⟩, ⟨13, true, (398061/1000000)⟩, ⟨468, true, (206873/1000000)⟩, ⟨248, true, (222857/1000000)⟩, ⟨149, true, (73949/250000)⟩, ⟨359, true, (19153/40000)⟩, ⟨349, false, (729609/1000000)⟩, ⟨148, false, (629901/1000000)⟩, ⟨245, true, (90957/250000)⟩, ⟨59, true, (386691/1000000)⟩, ⟨58, true, (23809/40000)⟩, ⟨49, true, (275449/500000)⟩, ⟨24, true, (155067/500000)⟩, ⟨379, true, (7403/50000)⟩, ⟨257, true, (75123/500000)⟩, ⟨456, true, (44457/250000)⟩, ⟨56, true, (113049/500000)⟩, ⟨26, true, (62067/500000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨239, false, (353523/500000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 35, 37, 38, 39, 40, 42, 43, 44, 45, 49, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 70, 72, 74, 76, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 8, [106, 89, 104, 21, 77], ⟨357, true, (59551/250000)⟩⟩, ⟨.polynomial 10, [105, 11, 49, 90, 78], ⟨578, true, (96309/500000)⟩⟩, ⟨.polynomial 52, [41, 14, 20, 98, 67], ⟨14, true, (421103/1000000)⟩⟩, ⟨.polynomial 53, [42, 92, 21, 27, 68], ⟨17, true, (56897/250000)⟩⟩, ⟨.polynomial 55, [103, 13, 102, 36, 33], ⟨269, true, (54459/250000)⟩⟩, ⟨.polynomial 79, [41, 94, 57, 96, 61], ⟨457, true, (54713/500000)⟩⟩, ⟨.polynomial 80, [42, 92, 22, 96, 39], ⟨478, true, (207371/1000000)⟩⟩, ⟨.polynomial 56, [31, 97, 58, 98, 35], ⟨179, true, (57463/500000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (57463/500000)⟩, ⟨478, true, (207371/1000000)⟩, ⟨457, true, (54713/500000)⟩, ⟨269, true, (54459/250000)⟩, ⟨17, true, (56897/250000)⟩, ⟨14, true, (421103/1000000)⟩, ⟨578, true, (96309/500000)⟩, ⟨357, true, (59551/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [15, 50, 111, 30, 86], ⟨129, true, (69673/500000)⟩⟩, ⟨.polynomial 58, [31, 40, 4, 99, 71], ⟨279, true, (44007/200000)⟩⟩, ⟨.polynomial 95, [104, 57, 103, 28, 23, 64, 91], ⟨169, true, (7347/40000)⟩⟩, ⟨.polynomial 59, [108, 7, 23, 37, 107, 115, 76], ⟨47, true, (266003/1000000)⟩⟩, ⟨.polynomial 81, [33, 67, 30, 16, 51, 110, 93], ⟨126, true, (53927/250000)⟩⟩, ⟨.polynomial 82, [63, 107, 112, 52, 118, 19, 51], ⟨26, true, (26201/200000)⟩⟩, ⟨.polynomial 60, [14, 108, 67, 53, 119, 35, 52], ⟨56, true, (47501/200000)⟩⟩, ⟨.polynomial 83, [120, 39, 50, 54, 3, 109, 53], ⟨67, true, (11099/62500)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (11099/62500)⟩, ⟨56, true, (47501/200000)⟩, ⟨26, true, (26201/200000)⟩, ⟨126, true, (53927/250000)⟩, ⟨47, true, (266003/1000000)⟩, ⟨169, true, (7347/40000)⟩, ⟨279, true, (44007/200000)⟩, ⟨129, true, (69673/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [121, 29, 48, 55, 65, 110, 54], ⟨69, true, (333343/1000000)⟩⟩, ⟨.polynomial 96, [5, 31, 10, 56, 36, 41, 55], ⟨78, true, (223071/500000)⟩⟩, ⟨.polynomial 62, [117, 32, 58, 24, 59, 112, 56], ⟨268, true, (153451/1000000)⟩⟩, ⟨.polynomial 97, [38, 112, 30, 24, 68, 53, 92], ⟨346, true, (198561/1000000)⟩⟩, ⟨.polynomial 63, [66, 113, 118, 35, 119, 63, 92], ⟨456, true, (179047/1000000)⟩⟩, ⟨.polynomial 84, [38, 126, 39, 120, 128, 0, 48], ⟨25, true, (25951/100000)⟩⟩, ⟨.polynomial 98, [129, 54, 13, 127, 125, 121, 49], ⟨29, true, (36153/250000)⟩⟩, ⟨.polynomial 64, [44, 128, 41, 3, 62, 2, 104], ⟨146, true, (51731/200000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (51731/200000)⟩, ⟨29, true, (36153/250000)⟩, ⟨25, true, (25951/100000)⟩, ⟨456, true, (179047/1000000)⟩, ⟨346, true, (198561/1000000)⟩, ⟨268, true, (153451/1000000)⟩, ⟨78, true, (223071/500000)⟩, ⟨69, true, (333343/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 99, [2, 115, 42, 60, 131, 18, 93], ⟨47, true, (16703/62500)⟩⟩, ⟨.polynomial 16, [75, 114, 125, 129, 132, 19, 104], ⟨257, true, (75533/500000)⟩⟩, ⟨.polynomial 100, [76, 18, 48, 22, 3, 117, 104], ⟨127, true, (54417/200000)⟩⟩, ⟨.polynomial 65, [124, 114, 39, 61, 48, 67, 65], ⟨568, true, (284543/1000000)⟩⟩, ⟨.polynomial 66, [29, 121, 42, 60, 123, 17, 66], ⟨689, true, (233293/1000000)⟩⟩, ⟨.polynomial 67, [125, 115, 71, 54, 42, 22, 73], ⟨178, true, (25521/100000)⟩⟩, ⟨.polynomial 68, [50, 22, 27, 81, 69, 120, 68], ⟨79, true, (215927/1000000)⟩⟩, ⟨.polynomial 18, [127, 117, 45, 121, 126, 23, 76], ⟨379, true, (149821/1000000)⟩⟩]
def state38 : List Endpoint := [⟨379, true, (149821/1000000)⟩, ⟨79, true, (215927/1000000)⟩, ⟨178, true, (25521/100000)⟩, ⟨689, true, (233293/1000000)⟩, ⟨568, true, (284543/1000000)⟩, ⟨127, true, (54417/200000)⟩, ⟨257, true, (75533/500000)⟩, ⟨47, true, (16703/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨379, true, (149821/1000000)⟩, ⟨79, true, (215927/1000000)⟩, ⟨178, true, (25521/100000)⟩, ⟨689, true, (233293/1000000)⟩, ⟨568, true, (284543/1000000)⟩, ⟨127, true, (54417/200000)⟩, ⟨257, true, (75533/500000)⟩, ⟨47, true, (16703/62500)⟩, ⟨146, true, (51731/200000)⟩, ⟨346, true, (198561/1000000)⟩, ⟨268, true, (153451/1000000)⟩, ⟨78, true, (223071/500000)⟩, ⟨69, true, (333343/1000000)⟩, ⟨67, true, (11099/62500)⟩, ⟨56, true, (47501/200000)⟩, ⟨26, true, (26201/200000)⟩, ⟨126, true, (53927/250000)⟩, ⟨169, true, (7347/40000)⟩, ⟨279, true, (44007/200000)⟩, ⟨129, true, (69673/500000)⟩, ⟨179, true, (57463/500000)⟩, ⟨478, true, (207371/1000000)⟩, ⟨457, true, (54713/500000)⟩, ⟨17, true, (56897/250000)⟩, ⟨14, true, (421103/1000000)⟩, ⟨578, true, (96309/500000)⟩, ⟨357, true, (59551/250000)⟩, ⟨356, true, (216881/1000000)⟩, ⟨389, true, (33969/125000)⟩, ⟨236, true, (5451/40000)⟩, ⟨36, true, (90859/500000)⟩, ⟨589, true, (11791/31250)⟩, ⟨489, true, (385109/1000000)⟩, ⟨138, true, (304449/1000000)⟩, ⟨48, true, (392873/1000000)⟩, ⟨135, true, (36883/50000)⟩, ⟨249, true, (736507/1000000)⟩, ⟨367, true, (22961/200000)⟩, ⟨137, true, (15441/40000)⟩, ⟨378, true, (92611/500000)⟩, ⟨346, false, (171451/500000)⟩, ⟨247, true, (48987/125000)⟩, ⟨267, true, (2939/25000)⟩, ⟨134, false, (706477/1000000)⟩, ⟨13, true, (398061/1000000)⟩, ⟨245, true, (90957/250000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨145, false, (323693517/800000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 34, 35, 36, 37, 40, 43, 46, 51, 53, 54, 55, 56, 57, 62, 68, 69, 70, 71, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 101, [45, 3, 87, 32, 88, 31, 57], ⟨456, true, (182491/1000000)⟩⟩, ⟨.polynomial 102, [89, 76, 43, 33, 42, 4, 58], ⟨467, true, (170267/1000000)⟩⟩, ⟨.polynomial 103, [99, 74, 46], ⟨123, true, (152973/500000)⟩⟩, ⟨.polynomial 85, [18, 97, 91], ⟨24, true, (63401/200000)⟩⟩, ⟨.polynomial 20, [34, 98, 13], ⟨34, true, (473279/1000000)⟩⟩, ⟨.polynomial 86, [35, 18, 42], ⟨37, true, (474107/1000000)⟩⟩, ⟨.polynomial 69, [13, 7, 85], ⟨49, true, (23047/40000)⟩⟩, ⟨.polynomial 21, [100, 30, 85], ⟨15, true, (103397/250000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (103397/250000)⟩, ⟨49, true, (23047/40000)⟩, ⟨37, true, (474107/1000000)⟩, ⟨34, true, (473279/1000000)⟩, ⟨24, true, (63401/200000)⟩, ⟨123, true, (152973/500000)⟩, ⟨467, true, (170267/1000000)⟩, ⟨456, true, (182491/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 70, [22, 99, 12], ⟨58, true, (76881/125000)⟩⟩, ⟨.polynomial 87, [102, 10, 86], ⟨59, true, (401927/1000000)⟩⟩, ⟨.polynomial 104, [39, 52, 47], ⟨237, true, (1152/3125)⟩⟩, ⟨.polynomial 72, [99, 98, 10], ⟨245, true, (368491/1000000)⟩⟩, ⟨.polynomial 105, [18, 17, 90], ⟨125, true, (516151/1000000)⟩⟩, ⟨.polynomial 73, [56, 69, 46], ⟨148, false, (311597/500000)⟩⟩, ⟨.polynomial 88, [54, 96, 66], ⟨349, false, (717187/1000000)⟩⟩, ⟨.polynomial 24, [98, 97, 32], ⟨139, true, (14787/40000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (14787/40000)⟩, ⟨349, false, (717187/1000000)⟩, ⟨148, false, (311597/500000)⟩, ⟨125, true, (516151/1000000)⟩, ⟨245, true, (368491/1000000)⟩, ⟨237, true, (1152/3125)⟩, ⟨59, true, (401927/1000000)⟩, ⟨58, true, (76881/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [38, 96, 94], ⟨145, true, (147713/500000)⟩⟩, ⟨.polynomial 74, [97, 96, 37], ⟨149, true, (150463/500000)⟩⟩, ⟨.polynomial 26, [39, 97, 93], ⟨489, true, (393371/1000000)⟩⟩, ⟨.polynomial 75, [97, 44, 21], ⟨158, true, (135207/250000)⟩⟩, ⟨.polynomial 76, [54, 93], ⟨248, true, (11269/50000)⟩⟩, ⟨.polynomial 28, [2, 73], ⟨468, true, (213687/1000000)⟩⟩, ⟨.polynomial 30, [14], ⟨13, true, (103397/250000)⟩⟩, ⟨.polynomial 31, [6], ⟨134, false, (352287/500000)⟩⟩]
def state41 : List Endpoint := [⟨134, false, (352287/500000)⟩, ⟨13, true, (103397/250000)⟩, ⟨468, true, (213687/1000000)⟩, ⟨248, true, (11269/50000)⟩, ⟨158, true, (135207/250000)⟩, ⟨489, true, (393371/1000000)⟩, ⟨149, true, (150463/500000)⟩, ⟨145, true, (147713/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [59], ⟨345, false, (13117/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [96, 34, 119, 55, 17, 60, 8], ⟨156, true, (48509/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [97, 35, 120, 56, 119, 52, 48], ⟨567, true, (116651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [98, 36, 121, 57, 50, 65, 107], ⟨167, true, (170421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [99, 37, 122, 58, 120, 12, 10], ⟨169, true, (23013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [98, 111, 41, 59, 40, 68, 104], ⟨678, true, (43509/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [96, 108, 53, 123, 45, 117, 46], ⟨267, true, (1507/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 109, 54, 124, 26, 117, 116], ⟨347, true, (69897/250000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (69897/250000)⟩, ⟨267, true, (1507/12500)⟩, ⟨678, true, (43509/250000)⟩, ⟨169, true, (23013/125000)⟩, ⟨167, true, (170421/1000000)⟩, ⟨567, true, (116651/1000000)⟩, ⟨156, true, (48509/125000)⟩, ⟨345, false, (13117/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [98, 110, 55, 125, 9, 87], ⟨137, false, (489769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [99, 111, 56, 126, 24, 13], ⟨578, true, (99111/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [98, 111, 35, 127, 30, 22, 70], ⟨247, true, (99793/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [96, 43, 51, 123, 125, 119, 68], ⟨368, true, (118489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [96, 115, 54, 1, 96], ⟨279, false, (361479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [97, 116, 55, 2, 16, 18], ⟨478, true, (13031/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [96, 114, 48, 54, 74, 20, 19], ⟨469, true, (19299/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [97, 115, 49, 55, 57, 59, 114], ⟨679, true, (28589/250000)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (28589/250000)⟩, ⟨469, true, (19299/50000)⟩, ⟨478, true, (13031/62500)⟩, ⟨279, false, (361479/1000000)⟩, ⟨368, true, (118489/1000000)⟩, ⟨247, true, (99793/250000)⟩, ⟨578, true, (99111/500000)⟩, ⟨137, false, (489769/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [95, 14, 123, 67, 17, 32], ⟨16, true, (46629/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, true⟩, [96, 15, 124, 68, 16, 17], ⟨346, false, (20999/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [97, 16, 125, 69, 17, 96], ⟨456, false, (11833/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [98, 121, 81, 69, 20, 35], ⟨17, true, (232153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [99, 122, 82, 70, 19, 20], ⟨347, false, (53469/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [12, 17, 82, 128, 22, 39], ⟨36, true, (186973/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 18, 83, 129, 43, 35], ⟨236, true, (28343/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 19, 84, 130, 82, 73], ⟨356, true, (218143/1000000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (218143/1000000)⟩, ⟨236, true, (28343/200000)⟩, ⟨36, true, (186973/1000000)⟩, ⟨347, false, (53469/125000)⟩, ⟨17, true, (232153/1000000)⟩, ⟨456, false, (11833/40000)⟩, ⟨346, false, (20999/62500)⟩, ⟨16, true, (46629/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨356, true, (218143/1000000)⟩, ⟨236, true, (28343/200000)⟩, ⟨36, true, (186973/1000000)⟩, ⟨347, false, (53469/125000)⟩, ⟨17, true, (232153/1000000)⟩, ⟨456, false, (11833/40000)⟩, ⟨346, false, (20999/62500)⟩, ⟨16, true, (46629/200000)⟩, ⟨679, true, (28589/250000)⟩, ⟨469, true, (19299/50000)⟩, ⟨478, true, (13031/62500)⟩, ⟨279, false, (361479/1000000)⟩, ⟨368, true, (118489/1000000)⟩, ⟨247, true, (99793/250000)⟩, ⟨578, true, (99111/500000)⟩, ⟨137, false, (489769/1000000)⟩, ⟨347, true, (69897/250000)⟩, ⟨267, true, (1507/12500)⟩, ⟨678, true, (43509/250000)⟩, ⟨169, true, (23013/125000)⟩, ⟨167, true, (170421/1000000)⟩, ⟨567, true, (116651/1000000)⟩, ⟨156, true, (48509/125000)⟩, ⟨345, false, (13117/50000)⟩, ⟨134, false, (352287/500000)⟩, ⟨13, true, (103397/250000)⟩, ⟨468, true, (213687/1000000)⟩, ⟨248, true, (11269/50000)⟩, ⟨149, true, (150463/500000)⟩, ⟨145, true, (147713/500000)⟩, ⟨139, true, (14787/40000)⟩, ⟨349, false, (717187/1000000)⟩, ⟨148, false, (311597/500000)⟩, ⟨125, true, (516151/1000000)⟩, ⟨245, true, (368491/1000000)⟩, ⟨59, true, (401927/1000000)⟩, ⟨58, true, (76881/125000)⟩, ⟨49, true, (23047/40000)⟩, ⟨24, true, (63401/200000)⟩, ⟨123, true, (152973/500000)⟩, ⟨467, true, (170267/1000000)⟩, ⟨456, true, (182491/1000000)⟩, ⟨379, true, (149821/1000000)⟩, ⟨178, true, (25521/100000)⟩, ⟨257, true, (75533/500000)⟩, ⟨346, true, (198561/1000000)⟩, ⟨268, true, (153451/1000000)⟩, ⟨69, true, (333343/1000000)⟩, ⟨56, true, (47501/200000)⟩, ⟨26, true, (26201/200000)⟩, ⟨129, true, (69673/500000)⟩, ⟨179, true, (57463/500000)⟩, ⟨14, true, (421103/1000000)⟩, ⟨357, true, (59551/250000)⟩, ⟨389, true, (33969/125000)⟩, ⟨138, true, (304449/1000000)⟩, ⟨135, true, (36883/50000)⟩, ⟨367, true, (22961/200000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (325677/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 44, 45, 46, 47, 48, 50, 54, 57, 58, 60, 62, 63, 67, 68, 72, 74, 76, 81, 83, 85, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 20, 57, 94, 24, 91], ⟨146, false, (38797/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [66, 52, 91, 92, 106, 8, 48], ⟨67, true, (183919/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [67, 53, 92, 93, 97, 57, 56], ⟨378, true, (582/3125)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [65, 23, 24, 92, 32, 44], ⟨457, true, (109489/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [66, 24, 25, 93, 66], ⟨167, false, (32513/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 91, 93, 19, 61, 60, 35], ⟨137, true, (389077/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 92, 94, 20, 6, 18, 99], ⟨367, true, (115277/1000000)⟩⟩, ⟨.polynomial 34, [24, 15], ⟨249, true, (370883/500000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (370883/500000)⟩, ⟨367, true, (115277/1000000)⟩, ⟨137, true, (389077/1000000)⟩, ⟨167, false, (32513/125000)⟩, ⟨457, true, (109489/1000000)⟩, ⟨378, true, (582/3125)⟩, ⟨67, true, (183919/1000000)⟩, ⟨146, false, (38797/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [1, 29], ⟨135, true, (369389/500000)⟩⟩, ⟨.polynomial 36, [11, 114, 54], ⟨34, true, (239267/500000)⟩⟩, ⟨.polynomial 106, [12, 8, 3], ⟨37, true, (486169/1000000)⟩⟩, ⟨.polynomial 37, [116, 113, 37], ⟨48, true, (399687/1000000)⟩⟩, ⟨.polynomial 1, [116, 16, 101], ⟨15, true, (418153/1000000)⟩⟩, ⟨.polynomial 89, [14, 30, 6], ⟨237, true, (23597/62500)⟩⟩, ⟨.polynomial 77, [31, 60, 32], ⟨278, true, (448047/1000000)⟩⟩, ⟨.polynomial 3, [31, 57, 105], ⟨349, true, (522409/1000000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (522409/1000000)⟩, ⟨278, true, (448047/1000000)⟩, ⟨237, true, (23597/62500)⟩, ⟨15, true, (418153/1000000)⟩, ⟨48, true, (399687/1000000)⟩, ⟨37, true, (486169/1000000)⟩, ⟨34, true, (239267/500000)⟩, ⟨135, true, (369389/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [110, 28, 103], ⟨138, true, (304489/1000000)⟩⟩, ⟨.polynomial 4, [111, 110, 36], ⟨139, true, (46263/125000)⟩⟩, ⟨.polynomial 43, [14, 109, 107], ⟨145, true, (295489/1000000)⟩⟩, ⟨.polynomial 5, [29, 109, 105], ⟨489, true, (6164/15625)⟩⟩, ⟨.polynomial 78, [109, 34, 63], ⟨158, true, (8538/15625)⟩⟩, ⟨.polynomial 45, [42, 109, 29], ⟨569, true, (324007/1000000)⟩⟩, ⟨.polynomial 90, [36, 110, 108], ⟨589, true, (192111/500000)⟩⟩, ⟨.polynomial 46, [61, 73, 130, 15, 95], ⟨29, true, (9167/62500)⟩⟩]
def state47 : List Endpoint := [⟨29, true, (9167/62500)⟩, ⟨589, true, (192111/500000)⟩, ⟨569, true, (324007/1000000)⟩, ⟨158, true, (8538/15625)⟩, ⟨489, true, (6164/15625)⟩, ⟨145, true, (295489/1000000)⟩, ⟨139, true, (46263/125000)⟩, ⟨138, true, (304489/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 91, [49, 17, 13, 118, 39], ⟨36, true, (94831/500000)⟩⟩, ⟨.polynomial 92, [64, 18, 11, 119, 40], ⟨236, true, (71851/500000)⟩⟩, ⟨.polynomial 107, [123, 9, 121, 17, 50], ⟨358, true, (160871/1000000)⟩⟩, ⟨.polynomial 48, [122, 9, 11, 10, 51], ⟨389, true, (34327/125000)⟩⟩, ⟨.polynomial 49, [19, 21, 81, 122, 43], ⟨356, true, (219117/1000000)⟩⟩, ⟨.polynomial 108, [67, 10, 81, 63, 101], ⟨45, true, (161273/500000)⟩⟩, ⟨.polynomial 51, [126, 10, 125, 58, 61], ⟨148, true, (183259/500000)⟩⟩, ⟨.polynomial 8, [137, 120, 135, 22, 108], ⟨357, true, (47679/200000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (47679/200000)⟩, ⟨148, true, (183259/500000)⟩, ⟨45, true, (161273/500000)⟩, ⟨356, true, (219117/1000000)⟩, ⟨389, true, (34327/125000)⟩, ⟨358, true, (160871/1000000)⟩, ⟨236, true, (71851/500000)⟩, ⟨36, true, (94831/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨357, true, (47679/200000)⟩, ⟨148, true, (183259/500000)⟩, ⟨45, true, (161273/500000)⟩, ⟨356, true, (219117/1000000)⟩, ⟨389, true, (34327/125000)⟩, ⟨358, true, (160871/1000000)⟩, ⟨236, true, (71851/500000)⟩, ⟨36, true, (94831/500000)⟩, ⟨29, true, (9167/62500)⟩, ⟨589, true, (192111/500000)⟩, ⟨569, true, (324007/1000000)⟩, ⟨158, true, (8538/15625)⟩, ⟨489, true, (6164/15625)⟩, ⟨145, true, (295489/1000000)⟩, ⟨139, true, (46263/125000)⟩, ⟨138, true, (304489/1000000)⟩, ⟨278, true, (448047/1000000)⟩, ⟨15, true, (418153/1000000)⟩, ⟨48, true, (399687/1000000)⟩, ⟨37, true, (486169/1000000)⟩, ⟨34, true, (239267/500000)⟩, ⟨135, true, (369389/500000)⟩, ⟨249, true, (370883/500000)⟩, ⟨367, true, (115277/1000000)⟩, ⟨137, true, (389077/1000000)⟩, ⟨167, false, (32513/125000)⟩, ⟨378, true, (582/3125)⟩, ⟨146, false, (38797/100000)⟩, ⟨347, false, (53469/125000)⟩, ⟨456, false, (11833/40000)⟩, ⟨346, false, (20999/62500)⟩, ⟨679, true, (28589/250000)⟩, ⟨469, true, (19299/50000)⟩, ⟨279, false, (361479/1000000)⟩, ⟨368, true, (118489/1000000)⟩, ⟨247, true, (99793/250000)⟩, ⟨267, true, (1507/12500)⟩, ⟨567, true, (116651/1000000)⟩, ⟨156, true, (48509/125000)⟩, ⟨345, false, (13117/50000)⟩, ⟨134, false, (352287/500000)⟩, ⟨13, true, (103397/250000)⟩, ⟨468, true, (213687/1000000)⟩, ⟨248, true, (11269/50000)⟩, ⟨149, true, (150463/500000)⟩, ⟨349, false, (717187/1000000)⟩, ⟨148, false, (311597/500000)⟩, ⟨125, true, (516151/1000000)⟩, ⟨245, true, (368491/1000000)⟩, ⟨59, true, (401927/1000000)⟩, ⟨58, true, (76881/125000)⟩, ⟨49, true, (23047/40000)⟩, ⟨24, true, (63401/200000)⟩, ⟨123, true, (152973/500000)⟩, ⟨467, true, (170267/1000000)⟩, ⟨456, true, (182491/1000000)⟩, ⟨379, true, (149821/1000000)⟩, ⟨257, true, (75533/500000)⟩, ⟨56, true, (47501/200000)⟩, ⟨26, true, (26201/200000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 37, 38, 40, 41, 43, 44, 45, 49, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 80, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 10, [105, 11, 50, 90, 79], ⟨578, true, (199183/1000000)⟩⟩, ⟨.polynomial 109, [40, 64, 6, 14, 22], ⟨458, false, (21873/100000)⟩⟩, ⟨.polynomial 52, [43, 15, 19, 99, 70], ⟨14, true, (86987/200000)⟩⟩, ⟨.polynomial 110, [44, 41, 20, 98, 71], ⟨16, true, (233643/1000000)⟩⟩, ⟨.polynomial 53, [45, 94, 21, 28, 72], ⟨17, true, (117857/500000)⟩⟩, ⟨.polynomial 55, [105, 15, 104, 37, 34], ⟨269, true, (111601/500000)⟩⟩, ⟨.polynomial 79, [41, 96, 63, 98, 66], ⟨457, true, (111061/1000000)⟩⟩, ⟨.polynomial 80, [42, 95, 23, 98, 40], ⟨478, true, (217969/1000000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (217969/1000000)⟩, ⟨457, true, (111061/1000000)⟩, ⟨269, true, (111601/500000)⟩, ⟨17, true, (117857/500000)⟩, ⟨16, true, (233643/1000000)⟩, ⟨14, true, (86987/200000)⟩, ⟨458, false, (21873/100000)⟩, ⟨578, true, (199183/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [32, 99, 64, 100, 36], ⟨179, true, (29291/250000)⟩⟩, ⟨.polynomial 111, [99, 40, 46, 0, 34], ⟨579, true, (93433/1000000)⟩⟩, ⟨.polynomial 57, [18, 54, 114, 32, 90], ⟨129, true, (71013/500000)⟩⟩, ⟨.polynomial 58, [33, 42, 5, 102, 77], ⟨279, true, (4519/20000)⟩⟩, ⟨.polynomial 95, [107, 61, 106, 29, 26, 70, 95], ⟨169, true, (192371/1000000)⟩⟩, ⟨.polynomial 59, [111, 8, 26, 32, 110, 118, 81], ⟨47, true, (17107/62500)⟩⟩, ⟨.polynomial 81, [35, 73, 31, 20, 55, 113, 97], ⟨126, true, (228893/1000000)⟩⟩, ⟨.polynomial 82, [67, 110, 115, 56, 121, 68, 55], ⟨26, true, (136817/1000000)⟩⟩]
def state50 : List Endpoint := [⟨26, true, (136817/1000000)⟩, ⟨126, true, (228893/1000000)⟩, ⟨47, true, (17107/62500)⟩, ⟨169, true, (192371/1000000)⟩, ⟨279, true, (4519/20000)⟩, ⟨129, true, (71013/500000)⟩, ⟨579, true, (93433/1000000)⟩, ⟨179, true, (29291/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [18, 111, 71, 57, 122, 37, 56], ⟨56, true, (61803/250000)⟩⟩, ⟨.polynomial 83, [123, 41, 71, 58, 3, 112, 57], ⟨67, true, (23429/125000)⟩⟩, ⟨.polynomial 61, [124, 32, 50, 59, 69, 113, 58], ⟨69, true, (14059/40000)⟩⟩, ⟨.polynomial 96, [5, 34, 11, 60, 37, 43, 59], ⟨78, true, (466949/1000000)⟩⟩, ⟨.polynomial 62, [120, 35, 62, 73, 63, 115, 60], ⟨268, true, (20341/125000)⟩⟩, ⟨.polynomial 97, [39, 115, 33, 28, 72, 55, 96], ⟨346, true, (26047/125000)⟩⟩, ⟨.polynomial 84, [69, 128, 39, 122, 129, 77, 49], ⟨25, true, (133853/500000)⟩⟩, ⟨.polynomial 98, [130, 55, 12, 129, 127, 123, 50], ⟨29, true, (7443/50000)⟩⟩]
def state51 : List Endpoint := [⟨29, true, (7443/50000)⟩, ⟨25, true, (133853/500000)⟩, ⟨346, true, (26047/125000)⟩, ⟨268, true, (20341/125000)⟩, ⟨78, true, (466949/1000000)⟩, ⟨69, true, (14059/40000)⟩, ⟨67, true, (23429/125000)⟩, ⟨56, true, (61803/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 112, [65, 56, 38, 130, 128, 2, 106], ⟨146, true, (13601/50000)⟩⟩, ⟨.polynomial 99, [2, 117, 42, 60, 132, 18, 97], ⟨47, true, (278599/1000000)⟩⟩, ⟨.polynomial 16, [78, 116, 127, 131, 133, 19, 107], ⟨257, true, (152311/1000000)⟩⟩, ⟨.polynomial 100, [79, 18, 49, 22, 3, 119, 107], ⟨127, true, (283533/1000000)⟩⟩, ⟨.polynomial 65, [126, 117, 41, 62, 49, 70, 68], ⟨568, true, (18319/62500)⟩⟩, ⟨.polynomial 66, [30, 123, 44, 61, 125, 16, 69], ⟨689, true, (9623/40000)⟩⟩, ⟨.polynomial 67, [127, 118, 74, 56, 44, 22, 75], ⟨178, true, (33479/125000)⟩⟩, ⟨.polynomial 68, [51, 22, 28, 87, 72, 122, 71], ⟨79, true, (226651/1000000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (226651/1000000)⟩, ⟨178, true, (33479/125000)⟩, ⟨689, true, (9623/40000)⟩, ⟨568, true, (18319/62500)⟩, ⟨127, true, (283533/1000000)⟩, ⟨257, true, (152311/1000000)⟩, ⟨47, true, (278599/1000000)⟩, ⟨146, true, (13601/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨79, true, (226651/1000000)⟩, ⟨178, true, (33479/125000)⟩, ⟨689, true, (9623/40000)⟩, ⟨568, true, (18319/62500)⟩, ⟨127, true, (283533/1000000)⟩, ⟨257, true, (152311/1000000)⟩, ⟨47, true, (278599/1000000)⟩, ⟨146, true, (13601/50000)⟩, ⟨346, true, (26047/125000)⟩, ⟨268, true, (20341/125000)⟩, ⟨78, true, (466949/1000000)⟩, ⟨69, true, (14059/40000)⟩, ⟨67, true, (23429/125000)⟩, ⟨56, true, (61803/250000)⟩, ⟨26, true, (136817/1000000)⟩, ⟨126, true, (228893/1000000)⟩, ⟨169, true, (192371/1000000)⟩, ⟨279, true, (4519/20000)⟩, ⟨129, true, (71013/500000)⟩, ⟨579, true, (93433/1000000)⟩, ⟨179, true, (29291/250000)⟩, ⟨478, true, (217969/1000000)⟩, ⟨457, true, (111061/1000000)⟩, ⟨17, true, (117857/500000)⟩, ⟨16, true, (233643/1000000)⟩, ⟨14, true, (86987/200000)⟩, ⟨458, false, (21873/100000)⟩, ⟨578, true, (199183/1000000)⟩, ⟨357, true, (47679/200000)⟩, ⟨356, true, (219117/1000000)⟩, ⟨389, true, (34327/125000)⟩, ⟨236, true, (71851/500000)⟩, ⟨36, true, (94831/500000)⟩, ⟨589, true, (192111/500000)⟩, ⟨489, true, (6164/15625)⟩, ⟨138, true, (304489/1000000)⟩, ⟨48, true, (399687/1000000)⟩, ⟨135, true, (369389/500000)⟩, ⟨249, true, (370883/500000)⟩, ⟨367, true, (115277/1000000)⟩, ⟨137, true, (389077/1000000)⟩, ⟨378, true, (582/3125)⟩, ⟨346, false, (20999/62500)⟩, ⟨247, true, (99793/250000)⟩, ⟨267, true, (1507/12500)⟩, ⟨134, false, (352287/500000)⟩, ⟨13, true, (103397/250000)⟩, ⟨148, false, (311597/500000)⟩, ⟨245, true, (368491/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨348, false, (22116533333/100000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨24, false, (218066786687/500000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 38, 39, 41, 44, 47, 50, 53, 54, 55, 56, 58, 62, 67, 68, 72, 73, 78, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 18, [86, 77, 35, 80, 85, 20, 47], ⟨379, true, (151773/1000000)⟩⟩, ⟨.polynomial 101, [49, 3, 89, 35, 90, 34, 60], ⟨456, true, (47171/250000)⟩⟩, ⟨.polynomial 102, [91, 79, 46, 36, 45, 4, 61], ⟨467, true, (8917/50000)⟩⟩, ⟨.polynomial 103, [100, 77, 49], ⟨123, true, (321473/1000000)⟩⟩, ⟨.polynomial 85, [18, 99, 93], ⟨24, true, (322817/1000000)⟩⟩, ⟨.polynomial 85, [80, 19, 100], ⟨246, false, (206317/1000000)⟩⟩, ⟨.polynomial 20, [38, 101, 14], ⟨34, true, (245519/500000)⟩⟩, ⟨.polynomial 113, [39, 20, 36], ⟨35, true, (655991/1000000)⟩⟩]
def state53 : List Endpoint := [⟨35, true, (655991/1000000)⟩, ⟨34, true, (245519/500000)⟩, ⟨246, false, (206317/1000000)⟩, ⟨24, true, (322817/1000000)⟩, ⟨123, true, (321473/1000000)⟩, ⟨467, true, (8917/50000)⟩, ⟨456, true, (47171/250000)⟩, ⟨379, true, (151773/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 86, [40, 20, 47], ⟨37, true, (492371/1000000)⟩⟩, ⟨.polynomial 69, [15, 9, 89], ⟨49, true, (2393/4000)⟩⟩, ⟨.polynomial 21, [104, 33, 89], ⟨15, true, (210857/500000)⟩⟩, ⟨.polynomial 70, [24, 103, 14], ⟨58, true, (158329/250000)⟩⟩, ⟨.polynomial 87, [106, 12, 31], ⟨59, true, (103271/250000)⟩⟩, ⟨.polynomial 104, [44, 57, 52], ⟨237, true, (379539/1000000)⟩⟩, ⟨.polynomial 72, [103, 102, 12], ⟨245, true, (93671/250000)⟩⟩, ⟨.polynomial 105, [20, 19, 94], ⟨125, true, (132211/250000)⟩⟩]
def state54 : List Endpoint := [⟨125, true, (132211/250000)⟩, ⟨245, true, (93671/250000)⟩, ⟨237, true, (379539/1000000)⟩, ⟨59, true, (103271/250000)⟩, ⟨58, true, (158329/250000)⟩, ⟨15, true, (210857/500000)⟩, ⟨49, true, (2393/4000)⟩, ⟨37, true, (492371/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 73, [61, 74, 51], ⟨148, false, (621251/1000000)⟩⟩, ⟨.polynomial 88, [59, 100, 72], ⟨349, false, (710269/1000000)⟩⟩, ⟨.polynomial 24, [102, 101, 34], ⟨139, true, (378371/1000000)⟩⟩, ⟨.polynomial 25, [41, 100, 98], ⟨145, true, (297061/1000000)⟩⟩, ⟨.polynomial 74, [101, 100, 40], ⟨149, true, (75791/250000)⟩⟩, ⟨.polynomial 26, [42, 101, 98], ⟨489, true, (403969/1000000)⟩⟩, ⟨.polynomial 75, [101, 49, 23], ⟨158, true, (112003/200000)⟩⟩, ⟨.polynomial 76, [59, 98], ⟨248, true, (229289/1000000)⟩⟩]
def state55 : List Endpoint := [⟨248, true, (229289/1000000)⟩, ⟨158, true, (112003/200000)⟩, ⟨489, true, (403969/1000000)⟩, ⟨149, true, (75791/250000)⟩, ⟨145, true, (297061/1000000)⟩, ⟨139, true, (378371/1000000)⟩, ⟨349, false, (710269/1000000)⟩, ⟨148, false, (621251/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 28, [2, 79], ⟨468, true, (54861/250000)⟩⟩, ⟨.polynomial 114, [51], ⟨348, false, (21873/100000)⟩⟩, ⟨.polynomial 30, [15], ⟨13, true, (210857/500000)⟩⟩, ⟨.polynomial 31, [7], ⟨134, false, (702939/1000000)⟩⟩, ⟨.polynomial 32, [65], ⟨345, false, (130611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [102, 37, 124, 61, 18, 66, 9], ⟨156, true, (196621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [103, 38, 125, 62, 124, 58, 52], ⟨567, true, (29327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [104, 39, 126, 63, 54, 71, 112], ⟨167, true, (175151/1000000)⟩⟩]
def state56 : List Endpoint := [⟨167, true, (175151/1000000)⟩, ⟨567, true, (29327/250000)⟩, ⟨156, true, (196621/500000)⟩, ⟨345, false, (130611/500000)⟩, ⟨134, false, (702939/1000000)⟩, ⟨13, true, (210857/500000)⟩, ⟨348, false, (21873/100000)⟩, ⟨468, true, (54861/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [103, 115, 43, 64, 42, 73, 109], ⟨678, true, (179089/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [101, 112, 56, 127, 47, 121, 48], ⟨267, true, (61909/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [102, 113, 57, 128, 27, 121, 120], ⟨347, true, (282633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [103, 114, 58, 129, 27, 72], ⟨357, true, (239191/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [104, 115, 59, 130, 9, 93], ⟨137, false, (3907/8000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [105, 116, 60, 131, 25, 14], ⟨578, true, (102323/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [104, 57, 38, 132, 33, 23, 76], ⟨247, true, (202973/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [104, 117, 131, 63, 39, 59, 116], ⟨679, true, (1814/15625)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (1814/15625)⟩, ⟨247, true, (202973/500000)⟩, ⟨578, true, (102323/500000)⟩, ⟨137, false, (3907/8000)⟩, ⟨357, true, (239191/1000000)⟩, ⟨347, true, (282633/1000000)⟩, ⟨267, true, (61909/500000)⟩, ⟨678, true, (179089/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨679, true, (1814/15625)⟩, ⟨247, true, (202973/500000)⟩, ⟨578, true, (102323/500000)⟩, ⟨137, false, (3907/8000)⟩, ⟨357, true, (239191/1000000)⟩, ⟨347, true, (282633/1000000)⟩, ⟨267, true, (61909/500000)⟩, ⟨678, true, (179089/1000000)⟩, ⟨167, true, (175151/1000000)⟩, ⟨567, true, (29327/250000)⟩, ⟨156, true, (196621/500000)⟩, ⟨345, false, (130611/500000)⟩, ⟨134, false, (702939/1000000)⟩, ⟨13, true, (210857/500000)⟩, ⟨348, false, (21873/100000)⟩, ⟨468, true, (54861/250000)⟩, ⟨248, true, (229289/1000000)⟩, ⟨489, true, (403969/1000000)⟩, ⟨149, true, (75791/250000)⟩, ⟨145, true, (297061/1000000)⟩, ⟨139, true, (378371/1000000)⟩, ⟨349, false, (710269/1000000)⟩, ⟨148, false, (621251/1000000)⟩, ⟨125, true, (132211/250000)⟩, ⟨245, true, (93671/250000)⟩, ⟨237, true, (379539/1000000)⟩, ⟨59, true, (103271/250000)⟩, ⟨58, true, (158329/250000)⟩, ⟨15, true, (210857/500000)⟩, ⟨49, true, (2393/4000)⟩, ⟨37, true, (492371/1000000)⟩, ⟨246, false, (206317/1000000)⟩, ⟨24, true, (322817/1000000)⟩, ⟨123, true, (321473/1000000)⟩, ⟨467, true, (8917/50000)⟩, ⟨456, true, (47171/250000)⟩, ⟨379, true, (151773/1000000)⟩, ⟨178, true, (33479/125000)⟩, ⟨257, true, (152311/1000000)⟩, ⟨146, true, (13601/50000)⟩, ⟨346, true, (26047/125000)⟩, ⟨268, true, (20341/125000)⟩, ⟨69, true, (14059/40000)⟩, ⟨56, true, (61803/250000)⟩, ⟨26, true, (136817/1000000)⟩, ⟨126, true, (228893/1000000)⟩, ⟨279, true, (4519/20000)⟩, ⟨129, true, (71013/500000)⟩, ⟨579, true, (93433/1000000)⟩, ⟨179, true, (29291/250000)⟩, ⟨478, true, (217969/1000000)⟩, ⟨14, true, (86987/200000)⟩, ⟨356, true, (219117/1000000)⟩, ⟨389, true, (34327/125000)⟩, ⟨138, true, (304489/1000000)⟩, ⟨135, true, (369389/500000)⟩, ⟨249, true, (370883/500000)⟩, ⟨367, true, (115277/1000000)⟩, ⟨137, true, (389077/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 41, 45, 47, 48, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 65, 69, 70, 75, 77, 78, 79, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 39, 45, 97, 99, 93, 54], ⟨368, true, (118493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [72, 89, 47, 2, 72], ⟨279, false, (70941/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [71, 88, 43, 47, 58, 20, 19], ⟨469, true, (393021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [70, 13, 95, 55, 16, 31], ⟨16, true, (240281/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [71, 91, 62, 8, 17, 32], ⟨17, true, (238223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [72, 92, 63, 9, 16, 17], ⟨347, false, (8499/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [9, 14, 63, 98, 19, 36], ⟨36, true, (193303/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [10, 15, 64, 99, 40, 32], ⟨236, true, (29631/200000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (29631/200000)⟩, ⟨36, true, (193303/1000000)⟩, ⟨347, false, (8499/20000)⟩, ⟨17, true, (238223/1000000)⟩, ⟨16, true, (240281/1000000)⟩, ⟨469, true, (393021/1000000)⟩, ⟨279, false, (70941/200000)⟩, ⟨368, true, (118493/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 16, 65, 100, 63, 12], ⟨356, true, (219931/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 17, 66, 101, 21, 98], ⟨146, false, (48181/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [76, 59, 98, 99, 113, 6, 52], ⟨67, true, (189957/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [77, 60, 99, 100, 104, 65, 64], ⟨378, true, (93467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [77, 12, 100, 46, 43, 83], ⟨247, false, (512729/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [78, 13, 101, 47, 78], ⟨467, false, (258189/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 99, 102, 64, 54, 13, 105], ⟨367, true, (115731/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [78, 23, 24, 102, 34, 50], ⟨457, true, (111537/1000000)⟩⟩]
def state59 : List Endpoint := [⟨457, true, (111537/1000000)⟩, ⟨367, true, (115731/1000000)⟩, ⟨467, false, (258189/1000000)⟩, ⟨247, false, (512729/1000000)⟩, ⟨378, true, (93467/500000)⟩, ⟨67, true, (189957/1000000)⟩, ⟨146, false, (48181/125000)⟩, ⟨356, true, (219931/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [79, 24, 25, 103, 79], ⟨167, false, (259447/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 102, 65, 19, 72, 71, 37], ⟨137, true, (9819/25000)⟩⟩, ⟨.polynomial 34, [24, 18], ⟨249, true, (186691/250000)⟩⟩, ⟨.polynomial 35, [4, 28], ⟨135, true, (739889/1000000)⟩⟩, ⟨.polynomial 36, [13, 123, 60], ⟨34, true, (494679/1000000)⟩⟩, ⟨.polynomial 115, [14, 64, 12], ⟨35, true, (330223/500000)⟩⟩, ⟨.polynomial 106, [15, 11, 7], ⟨37, true, (498991/1000000)⟩⟩, ⟨.polynomial 37, [126, 123, 38], ⟨48, true, (101361/250000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (101361/250000)⟩, ⟨37, true, (498991/1000000)⟩, ⟨35, true, (330223/500000)⟩, ⟨34, true, (494679/1000000)⟩, ⟨135, true, (739889/1000000)⟩, ⟨249, true, (186691/250000)⟩, ⟨137, true, (9819/25000)⟩, ⟨167, false, (259447/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 1, [126, 19, 111], ⟨15, true, (424223/1000000)⟩⟩, ⟨.polynomial 89, [17, 31, 10], ⟨237, true, (48463/125000)⟩⟩, ⟨.polynomial 77, [32, 67, 33], ⟨278, true, (93127/200000)⟩⟩, ⟨.polynomial 3, [32, 63, 115], ⟨349, true, (263703/500000)⟩⟩, ⟨.polynomial 42, [120, 27, 114], ⟨138, true, (304493/1000000)⟩⟩, ⟨.polynomial 43, [13, 118, 116], ⟨145, true, (297537/1000000)⟩⟩, ⟨.polynomial 78, [117, 32, 67], ⟨158, true, (282739/500000)⟩⟩, ⟨.polynomial 90, [33, 79, 116], ⟨589, true, (391079/1000000)⟩⟩]
def state61 : List Endpoint := [⟨589, true, (391079/1000000)⟩, ⟨158, true, (282739/500000)⟩, ⟨145, true, (297537/1000000)⟩, ⟨138, true, (304493/1000000)⟩, ⟨349, true, (263703/500000)⟩, ⟨278, true, (93127/200000)⟩, ⟨237, true, (48463/125000)⟩, ⟨15, true, (424223/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨589, true, (391079/1000000)⟩, ⟨158, true, (282739/500000)⟩, ⟨145, true, (297537/1000000)⟩, ⟨138, true, (304493/1000000)⟩, ⟨349, true, (263703/500000)⟩, ⟨278, true, (93127/200000)⟩, ⟨237, true, (48463/125000)⟩, ⟨15, true, (424223/1000000)⟩, ⟨48, true, (101361/250000)⟩, ⟨37, true, (498991/1000000)⟩, ⟨35, true, (330223/500000)⟩, ⟨34, true, (494679/1000000)⟩, ⟨135, true, (739889/1000000)⟩, ⟨249, true, (186691/250000)⟩, ⟨137, true, (9819/25000)⟩, ⟨167, false, (259447/1000000)⟩, ⟨367, true, (115731/1000000)⟩, ⟨467, false, (258189/1000000)⟩, ⟨247, false, (512729/1000000)⟩, ⟨378, true, (93467/500000)⟩, ⟨146, false, (48181/125000)⟩, ⟨347, false, (8499/20000)⟩, ⟨469, true, (393021/1000000)⟩, ⟨279, false, (70941/200000)⟩, ⟨368, true, (118493/1000000)⟩, ⟨679, true, (1814/15625)⟩, ⟨247, true, (202973/500000)⟩, ⟨137, false, (3907/8000)⟩, ⟨357, true, (239191/1000000)⟩, ⟨267, true, (61909/500000)⟩, ⟨567, true, (29327/250000)⟩, ⟨156, true, (196621/500000)⟩, ⟨345, false, (130611/500000)⟩, ⟨134, false, (702939/1000000)⟩, ⟨13, true, (210857/500000)⟩, ⟨348, false, (21873/100000)⟩, ⟨468, true, (54861/250000)⟩, ⟨248, true, (229289/1000000)⟩, ⟨489, true, (403969/1000000)⟩, ⟨149, true, (75791/250000)⟩, ⟨139, true, (378371/1000000)⟩, ⟨349, false, (710269/1000000)⟩, ⟨148, false, (621251/1000000)⟩, ⟨125, true, (132211/250000)⟩, ⟨245, true, (93671/250000)⟩, ⟨59, true, (103271/250000)⟩, ⟨58, true, (158329/250000)⟩, ⟨49, true, (2393/4000)⟩, ⟨24, true, (322817/1000000)⟩, ⟨123, true, (321473/1000000)⟩, ⟨467, true, (8917/50000)⟩, ⟨456, true, (47171/250000)⟩, ⟨379, true, (151773/1000000)⟩, ⟨257, true, (152311/1000000)⟩, ⟨56, true, (61803/250000)⟩, ⟨26, true, (136817/1000000)⟩, ⟨129, true, (71013/500000)⟩, ⟨14, true, (86987/200000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨14, false, (635463/1000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4901338601/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 26, 29, 30, 31, 32, 33, 35, 36, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 61, 64, 65, 66, 67, 68, 70, 75, 76, 79, 83, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 46, [48, 56, 103, 13, 71], ⟨29, true, (74723/500000)⟩⟩, ⟨.polynomial 91, [35, 17, 10, 92, 28], ⟨36, true, (38991/200000)⟩⟩, ⟨.polynomial 92, [51, 18, 8, 93, 29], ⟨236, true, (150009/1000000)⟩⟩, ⟨.polynomial 107, [97, 6, 95, 15, 36], ⟨358, true, (161393/1000000)⟩⟩, ⟨.polynomial 48, [96, 44, 8, 7, 37], ⟨389, true, (69629/250000)⟩⟩, ⟨.polynomial 49, [17, 21, 33, 96, 32], ⟨356, true, (220881/1000000)⟩⟩, ⟨.polynomial 108, [54, 8, 63, 50, 77], ⟨45, true, (335727/1000000)⟩⟩, ⟨.polynomial 51, [100, 45, 99, 46, 48], ⟨148, true, (189161/500000)⟩⟩]
def state62 : List Endpoint := [⟨148, true, (189161/500000)⟩, ⟨45, true, (335727/1000000)⟩, ⟨356, true, (220881/1000000)⟩, ⟨389, true, (69629/250000)⟩, ⟨358, true, (161393/1000000)⟩, ⟨236, true, (150009/1000000)⟩, ⟨36, true, (38991/200000)⟩, ⟨29, true, (74723/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 8, [18, 94, 109, 20, 84], ⟨357, true, (48029/200000)⟩⟩, ⟨.polynomial 10, [110, 10, 55, 95, 85], ⟨578, true, (102791/500000)⟩⟩, ⟨.polynomial 109, [42, 71, 6, 12, 22], ⟨458, false, (216541/1000000)⟩⟩, ⟨.polynomial 52, [45, 13, 18, 104, 77], ⟨14, true, (110749/250000)⟩⟩, ⟨.polynomial 110, [46, 43, 19, 103, 78], ⟨16, true, (120277/500000)⟩⟩, ⟨.polynomial 53, [47, 99, 20, 27, 79], ⟨17, true, (120599/500000)⟩⟩, ⟨.polynomial 116, [110, 39, 43, 36, 31], ⟨269, true, (28787/125000)⟩⟩, ⟨.polynomial 79, [41, 101, 68, 103, 73], ⟨457, true, (112679/1000000)⟩⟩]
def state63 : List Endpoint := [⟨457, true, (112679/1000000)⟩, ⟨269, true, (28787/125000)⟩, ⟨17, true, (120599/500000)⟩, ⟨16, true, (120277/500000)⟩, ⟨14, true, (110749/250000)⟩, ⟨458, false, (216541/1000000)⟩, ⟨578, true, (102791/500000)⟩, ⟨357, true, (48029/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 80, [42, 100, 21, 103, 39], ⟨478, true, (228519/1000000)⟩⟩, ⟨.polynomial 56, [31, 104, 69, 105, 38], ⟨179, true, (11917/100000)⟩⟩, ⟨.polynomial 111, [104, 43, 48, 0, 33], ⟨579, true, (95497/1000000)⟩⟩, ⟨.polynomial 57, [18, 58, 119, 32, 96], ⟨129, true, (144077/1000000)⟩⟩, ⟨.polynomial 58, [33, 45, 5, 107, 84], ⟨279, true, (115683/500000)⟩⟩, ⟨.polynomial 117, [112, 122, 37, 28, 35, 75, 101], ⟨167, true, (181439/1000000)⟩⟩, ⟨.polynomial 95, [113, 67, 112, 29, 62, 76, 102], ⟨169, true, (200853/1000000)⟩⟩, ⟨.polynomial 59, [117, 9, 25, 32, 116, 124, 89], ⟨47, true, (280291/1000000)⟩⟩]
def state64 : List Endpoint := [⟨47, true, (280291/1000000)⟩, ⟨169, true, (200853/1000000)⟩, ⟨167, true, (181439/1000000)⟩, ⟨279, true, (115683/500000)⟩, ⟨129, true, (144077/1000000)⟩, ⟨579, true, (95497/1000000)⟩, ⟨179, true, (11917/100000)⟩, ⟨478, true, (228519/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [36, 79, 31, 21, 58, 119, 104], ⟨126, true, (119573/500000)⟩⟩, ⟨.polynomial 82, [73, 116, 121, 59, 127, 74, 58], ⟨26, true, (70517/500000)⟩⟩, ⟨.polynomial 60, [19, 117, 77, 60, 128, 38, 59], ⟨56, true, (127751/500000)⟩⟩, ⟨.polynomial 118, [102, 60, 20, 30, 116, 61, 39], ⟨48, false, (633667/1000000)⟩⟩, ⟨.polynomial 83, [130, 42, 78, 62, 4, 119, 61], ⟨67, true, (196037/1000000)⟩⟩, ⟨.polynomial 61, [131, 69, 51, 63, 76, 120, 62], ⟨69, true, (364993/1000000)⟩⟩, ⟨.polynomial 96, [6, 33, 13, 64, 38, 44, 63], ⟨78, true, (485047/1000000)⟩⟩, ⟨.polynomial 62, [127, 34, 67, 80, 68, 122, 64], ⟨268, true, (170977/1000000)⟩⟩]
def state65 : List Endpoint := [⟨268, true, (170977/1000000)⟩, ⟨78, true, (485047/1000000)⟩, ⟨69, true, (364993/1000000)⟩, ⟨67, true, (196037/1000000)⟩, ⟨48, false, (633667/1000000)⟩, ⟨56, true, (127751/500000)⟩, ⟨26, true, (70517/500000)⟩, ⟨126, true, (119573/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 97, [40, 122, 70, 30, 79, 56, 104], ⟨346, true, (21657/100000)⟩⟩, ⟨.polynomial 84, [76, 135, 40, 129, 136, 84, 53], ⟨25, true, (275479/1000000)⟩⟩, ⟨.polynomial 98, [137, 56, 14, 136, 134, 130, 54], ⟨29, true, (38007/250000)⟩⟩, ⟨.polynomial 112, [69, 57, 75, 137, 135, 2, 114], ⟨146, true, (281753/1000000)⟩⟩, ⟨.polynomial 99, [2, 124, 43, 62, 139, 20, 105], ⟨47, true, (287103/1000000)⟩⟩, ⟨.polynomial 16, [85, 123, 134, 138, 140, 21, 115], ⟨257, true, (76699/500000)⟩⟩, ⟨.polynomial 100, [86, 20, 51, 24, 3, 126, 115], ⟨127, true, (9131/31250)⟩⟩, ⟨.polynomial 65, [133, 124, 41, 63, 51, 75, 72], ⟨568, true, (30053/100000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (30053/100000)⟩, ⟨127, true, (9131/31250)⟩, ⟨257, true, (76699/500000)⟩, ⟨47, true, (287103/1000000)⟩, ⟨146, true, (281753/1000000)⟩, ⟨29, true, (38007/250000)⟩, ⟨25, true, (275479/1000000)⟩, ⟨346, true, (21657/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, true, (30053/100000)⟩, ⟨127, true, (9131/31250)⟩, ⟨257, true, (76699/500000)⟩, ⟨47, true, (287103/1000000)⟩, ⟨146, true, (281753/1000000)⟩, ⟨29, true, (38007/250000)⟩, ⟨346, true, (21657/100000)⟩, ⟨268, true, (170977/1000000)⟩, ⟨78, true, (485047/1000000)⟩, ⟨69, true, (364993/1000000)⟩, ⟨67, true, (196037/1000000)⟩, ⟨48, false, (633667/1000000)⟩, ⟨56, true, (127751/500000)⟩, ⟨26, true, (70517/500000)⟩, ⟨126, true, (119573/500000)⟩, ⟨169, true, (200853/1000000)⟩, ⟨167, true, (181439/1000000)⟩, ⟨279, true, (115683/500000)⟩, ⟨579, true, (95497/1000000)⟩, ⟨179, true, (11917/100000)⟩, ⟨478, true, (228519/1000000)⟩, ⟨457, true, (112679/1000000)⟩, ⟨17, true, (120599/500000)⟩, ⟨16, true, (120277/500000)⟩, ⟨14, true, (110749/250000)⟩, ⟨458, false, (216541/1000000)⟩, ⟨578, true, (102791/500000)⟩, ⟨357, true, (48029/200000)⟩, ⟨148, true, (189161/500000)⟩, ⟨356, true, (220881/1000000)⟩, ⟨389, true, (69629/250000)⟩, ⟨236, true, (150009/1000000)⟩, ⟨36, true, (38991/200000)⟩, ⟨589, true, (391079/1000000)⟩, ⟨138, true, (304493/1000000)⟩, ⟨34, true, (494679/1000000)⟩, ⟨135, true, (739889/1000000)⟩, ⟨249, true, (186691/250000)⟩, ⟨137, true, (9819/25000)⟩, ⟨367, true, (115731/1000000)⟩, ⟨247, false, (512729/1000000)⟩, ⟨378, true, (93467/500000)⟩, ⟨469, true, (393021/1000000)⟩, ⟨247, true, (202973/500000)⟩, ⟨267, true, (61909/500000)⟩, ⟨134, false, (702939/1000000)⟩, ⟨13, true, (210857/500000)⟩, ⟨348, false, (21873/100000)⟩, ⟨489, true, (403969/1000000)⟩, ⟨149, true, (75791/250000)⟩, ⟨139, true, (378371/1000000)⟩, ⟨349, false, (710269/1000000)⟩, ⟨148, false, (621251/1000000)⟩, ⟨245, true, (93671/250000)⟩, ⟨24, true, (322817/1000000)⟩, ⟨379, true, (151773/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 40, 43, 51, 52, 53, 54, 56, 58, 59, 62, 66, 69, 73, 74, 75, 78, 79, 80, 81, 82, 84, 88, 92, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141, 142, 143, 144] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 66, [28, 87, 34, 42, 89, 15, 45], ⟨689, true, (246871/1000000)⟩⟩, ⟨.polynomial 67, [91, 82, 50, 42, 51, 21, 52], ⟨178, true, (279481/1000000)⟩⟩, ⟨.polynomial 68, [37, 21, 26, 57, 48, 86, 47], ⟨79, true, (47061/200000)⟩⟩, ⟨.polynomial 18, [93, 84, 37, 87, 92, 22, 55], ⟨379, true, (152549/1000000)⟩⟩, ⟨.polynomial 101, [57, 3, 96, 52, 97, 37, 69], ⟨456, true, (48743/250000)⟩⟩, ⟨.polynomial 102, [98, 86, 49, 53, 48, 4, 70], ⟨467, true, (93061/500000)⟩⟩, ⟨.polynomial 103, [106, 85, 52], ⟨123, true, (329599/1000000)⟩⟩, ⟨.polynomial 119, [61, 86, 76], ⟨14, false, (158449/250000)⟩⟩]
def state67 : List Endpoint := [⟨14, false, (158449/250000)⟩, ⟨123, true, (329599/1000000)⟩, ⟨467, true, (93061/500000)⟩, ⟨456, true, (48743/250000)⟩, ⟨379, true, (152549/1000000)⟩, ⟨79, true, (47061/200000)⟩, ⟨178, true, (279481/1000000)⟩, ⟨689, true, (246871/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 85, [21, 106, 101], ⟨24, true, (163517/500000)⟩⟩, ⟨.polynomial 20, [41, 107, 15], ⟨34, true, (20181/40000)⟩⟩, ⟨.polynomial 113, [42, 22, 39], ⟨35, true, (335669/500000)⟩⟩, ⟨.polynomial 69, [14, 8, 95], ⟨49, true, (38463/62500)⟩⟩, ⟨.polynomial 21, [109, 34, 95], ⟨15, true, (213599/500000)⟩⟩, ⟨.polynomial 70, [25, 108, 13], ⟨58, true, (81129/125000)⟩⟩, ⟨.polynomial 87, [111, 11, 32], ⟨59, true, (211901/500000)⟩⟩, ⟨.polynomial 104, [46, 59, 54], ⟨237, true, (194779/500000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (194779/500000)⟩, ⟨59, true, (211901/500000)⟩, ⟨58, true, (81129/125000)⟩, ⟨15, true, (213599/500000)⟩, ⟨49, true, (38463/62500)⟩, ⟨35, true, (335669/500000)⟩, ⟨34, true, (20181/40000)⟩, ⟨24, true, (163517/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [109, 108, 11], ⟨245, true, (95243/250000)⟩⟩, ⟨.polynomial 120, [110, 31, 21], ⟨124, true, (613899/1000000)⟩⟩, ⟨.polynomial 105, [20, 19, 101], ⟨125, true, (53859/100000)⟩⟩, ⟨.polynomial 121, [64, 107, 23], ⟨346, false, (164093/500000)⟩⟩, ⟨.polynomial 73, [65, 67, 54], ⟨148, false, (77147/125000)⟩⟩, ⟨.polynomial 88, [1, 108, 83], ⟨349, false, (702471/1000000)⟩⟩, ⟨.polynomial 24, [110, 109, 37], ⟨139, true, (386853/1000000)⟩⟩, ⟨.polynomial 25, [44, 108, 106], ⟨145, true, (298679/1000000)⟩⟩]
def state69 : List Endpoint := [⟨145, true, (298679/1000000)⟩, ⟨139, true, (386853/1000000)⟩, ⟨349, false, (702471/1000000)⟩, ⟨148, false, (77147/125000)⟩, ⟨346, false, (164093/500000)⟩, ⟨125, true, (53859/100000)⟩, ⟨124, true, (613899/1000000)⟩, ⟨245, true, (95243/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 74, [109, 108, 43], ⟨149, true, (30517/100000)⟩⟩, ⟨.polynomial 26, [45, 109, 106], ⟨489, true, (414519/1000000)⟩⟩, ⟨.polynomial 75, [109, 52, 24], ⟨158, true, (578063/1000000)⟩⟩, ⟨.polynomial 28, [1, 89], ⟨468, true, (9007/40000)⟩⟩, ⟨.polynomial 114, [53], ⟨348, false, (216541/1000000)⟩⟩, ⟨.polynomial 30, [16], ⟨13, true, (213599/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨134, false, (701321/1000000)⟩⟩, ⟨.polynomial 32, [67], ⟨345, false, (260111/1000000)⟩⟩]
def state70 : List Endpoint := [⟨345, false, (260111/1000000)⟩, ⟨134, false, (701321/1000000)⟩, ⟨13, true, (213599/500000)⟩, ⟨348, false, (216541/1000000)⟩, ⟨468, true, (9007/40000)⟩, ⟨158, true, (578063/1000000)⟩, ⟨489, true, (414519/1000000)⟩, ⟨149, true, (30517/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [110, 38, 130, 64, 19, 68, 8], ⟨156, true, (198729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [111, 39, 131, 65, 130, 60, 54], ⟨567, true, (118131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [110, 121, 43, 66, 42, 75, 115], ⟨678, true, (45791/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [109, 118, 57, 132, 48, 127, 49], ⟨267, true, (1263/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [110, 119, 58, 133, 26, 127, 126], ⟨347, true, (142473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [111, 120, 59, 134, 26, 73], ⟨357, true, (242013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [112, 121, 60, 135, 8, 102], ⟨137, false, (97487/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [113, 122, 61, 136, 25, 12], ⟨578, true, (52609/250000)⟩⟩]
def state71 : List Endpoint := [⟨578, true, (52609/250000)⟩, ⟨137, false, (97487/200000)⟩, ⟨357, true, (242013/1000000)⟩, ⟨347, true, (142473/500000)⟩, ⟨267, true, (1263/10000)⟩, ⟨678, true, (45791/250000)⟩, ⟨567, true, (118131/1000000)⟩, ⟨156, true, (198729/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨578, true, (52609/250000)⟩, ⟨137, false, (97487/200000)⟩, ⟨357, true, (242013/1000000)⟩, ⟨347, true, (142473/500000)⟩, ⟨267, true, (1263/10000)⟩, ⟨678, true, (45791/250000)⟩, ⟨567, true, (118131/1000000)⟩, ⟨156, true, (198729/500000)⟩, ⟨345, false, (260111/1000000)⟩, ⟨134, false, (701321/1000000)⟩, ⟨13, true, (213599/500000)⟩, ⟨348, false, (216541/1000000)⟩, ⟨468, true, (9007/40000)⟩, ⟨489, true, (414519/1000000)⟩, ⟨149, true, (30517/100000)⟩, ⟨145, true, (298679/1000000)⟩, ⟨139, true, (386853/1000000)⟩, ⟨349, false, (702471/1000000)⟩, ⟨148, false, (77147/125000)⟩, ⟨125, true, (53859/100000)⟩, ⟨124, true, (613899/1000000)⟩, ⟨245, true, (95243/250000)⟩, ⟨237, true, (194779/500000)⟩, ⟨59, true, (211901/500000)⟩, ⟨15, true, (213599/500000)⟩, ⟨49, true, (38463/62500)⟩, ⟨34, true, (20181/40000)⟩, ⟨24, true, (163517/500000)⟩, ⟨14, false, (158449/250000)⟩, ⟨123, true, (329599/1000000)⟩, ⟨467, true, (93061/500000)⟩, ⟨456, true, (48743/250000)⟩, ⟨379, true, (152549/1000000)⟩, ⟨79, true, (47061/200000)⟩, ⟨689, true, (246871/1000000)⟩, ⟨257, true, (76699/500000)⟩, ⟨146, true, (281753/1000000)⟩, ⟨29, true, (38007/250000)⟩, ⟨346, true, (21657/100000)⟩, ⟨268, true, (170977/1000000)⟩, ⟨69, true, (364993/1000000)⟩, ⟨67, true, (196037/1000000)⟩, ⟨48, false, (633667/1000000)⟩, ⟨56, true, (127751/500000)⟩, ⟨26, true, (70517/500000)⟩, ⟨126, true, (119573/500000)⟩, ⟨167, true, (181439/1000000)⟩, ⟨279, true, (115683/500000)⟩, ⟨579, true, (95497/1000000)⟩, ⟨179, true, (11917/100000)⟩, ⟨478, true, (228519/1000000)⟩, ⟨16, true, (120277/500000)⟩, ⟨14, true, (110749/250000)⟩, ⟨389, true, (69629/250000)⟩, ⟨138, true, (304493/1000000)⟩, ⟨135, true, (739889/1000000)⟩, ⟨249, true, (186691/250000)⟩, ⟨137, true, (9819/25000)⟩, ⟨367, true, (115731/1000000)⟩, ⟨247, false, (512729/1000000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨489, false, (576336666249/1000000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨345, true, (29321/200000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 63, 64, 70, 74, 76, 77, 78, 79, 80, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 48, 33, 101, 27, 21, 56], ⟨247, true, (411817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [76, 87, 100, 52, 34, 50, 86], ⟨679, true, (14707/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, false⟩, [76, 36, 42, 101, 44, 67], ⟨468, false, (90037/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 39, 48, 100, 101, 96, 57], ⟨368, true, (59247/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,4, true⟩, [63, 34, 8, 101, 63], ⟨246, false, (200307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [77, 93, 52, 4, 77], ⟨279, false, (174417/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 92, 45, 51, 62, 20, 19], ⟨469, true, (399747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [16, 43, 99, 45, 33, 17], ⟨36, true, (198823/1000000)⟩⟩]
def state72 : List Endpoint := [⟨36, true, (198823/1000000)⟩, ⟨469, true, (399747/1000000)⟩, ⟨279, false, (174417/500000)⟩, ⟨246, false, (200307/1000000)⟩, ⟨368, true, (59247/500000)⟩, ⟨468, false, (90037/250000)⟩, ⟨679, true, (14707/125000)⟩, ⟨247, true, (411817/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [76, 95, 65, 10, 18, 32], ⟨17, true, (60791/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [77, 96, 66, 11, 17, 18], ⟨347, false, (84367/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 56, 68, 102, 39, 32], ⟨236, true, (152581/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 57, 69, 103, 66, 13], ⟨356, true, (44369/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 58, 70, 104, 21, 101], ⟨146, false, (47907/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [80, 62, 101, 102, 106, 67, 66], ⟨378, true, (187867/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [80, 12, 102, 44, 41, 58, 51], ⟨27, true, (38449/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [81, 13, 103, 45, 10, 87], ⟨247, false, (508683/1000000)⟩⟩]
def state73 : List Endpoint := [⟨247, false, (508683/1000000)⟩, ⟨27, true, (38449/200000)⟩, ⟨378, true, (187867/1000000)⟩, ⟨146, false, (47907/125000)⟩, ⟨356, true, (44369/200000)⟩, ⟨236, true, (152581/1000000)⟩, ⟨347, false, (84367/200000)⟩, ⟨17, true, (60791/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [82, 14, 104, 46, 82], ⟨467, false, (256629/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [82, 102, 105, 67, 55, 13, 108], ⟨367, true, (117053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [82, 64, 24, 105, 33, 49], ⟨457, true, (113709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [83, 65, 25, 106, 83], ⟨167, false, (4041/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 105, 68, 20, 75, 74, 36], ⟨137, true, (79289/200000)⟩⟩, ⟨.polynomial 34, [25, 19], ⟨249, true, (375403/500000)⟩⟩, ⟨.polynomial 35, [4, 28], ⟨135, true, (371017/500000)⟩⟩, ⟨.polynomial 36, [15, 125, 61], ⟨34, true, (508393/1000000)⟩⟩]
def state74 : List Endpoint := [⟨34, true, (508393/1000000)⟩, ⟨135, true, (371017/500000)⟩, ⟨249, true, (375403/500000)⟩, ⟨137, true, (79289/200000)⟩, ⟨167, false, (4041/15625)⟩, ⟨457, true, (113709/1000000)⟩, ⟨367, true, (117053/1000000)⟩, ⟨467, false, (256629/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 115, [16, 67, 12], ⟨35, true, (67617/100000)⟩⟩, ⟨.polynomial 106, [17, 66, 7], ⟨37, true, (511913/1000000)⟩⟩, ⟨.polynomial 122, [18, 66, 117], ⟨39, true, (41051/62500)⟩⟩, ⟨.polynomial 37, [129, 126, 39], ⟨48, true, (16447/40000)⟩⟩, ⟨.polynomial 1, [129, 19, 115], ⟨15, true, (107291/250000)⟩⟩, ⟨.polynomial 89, [18, 33, 11], ⟨237, true, (197967/500000)⟩⟩, ⟨.polynomial 77, [34, 69, 35], ⟨278, true, (480441/1000000)⟩⟩, ⟨.polynomial 3, [34, 63, 119], ⟨349, true, (106099/200000)⟩⟩]
def state75 : List Endpoint := [⟨349, true, (106099/200000)⟩, ⟨278, true, (480441/1000000)⟩, ⟨237, true, (197967/500000)⟩, ⟨15, true, (107291/250000)⟩, ⟨48, true, (16447/40000)⟩, ⟨39, true, (41051/62500)⟩, ⟨37, true, (511913/1000000)⟩, ⟨35, true, (67617/100000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 42, [124, 28, 118], ⟨138, true, (152247/500000)⟩⟩, ⟨.polynomial 43, [14, 122, 120], ⟨145, true, (299709/1000000)⟩⟩, ⟨.polynomial 90, [34, 82, 119], ⟨589, true, (398933/1000000)⟩⟩, ⟨.polynomial 91, [45, 17, 9, 127, 36], ⟨36, true, (200257/1000000)⟩⟩, ⟨.polynomial 92, [65, 18, 6, 128, 37], ⟨236, true, (38673/250000)⟩⟩, ⟨.polynomial 107, [132, 4, 130, 14, 46], ⟨358, true, (3241/20000)⟩⟩, ⟨.polynomial 48, [131, 54, 6, 5, 47], ⟨389, true, (2253/8000)⟩⟩, ⟨.polynomial 49, [16, 21, 41, 131, 40], ⟨356, true, (224367/1000000)⟩⟩]
def state76 : List Endpoint := [⟨356, true, (224367/1000000)⟩, ⟨389, true, (2253/8000)⟩, ⟨358, true, (3241/20000)⟩, ⟨236, true, (38673/250000)⟩, ⟨36, true, (200257/1000000)⟩, ⟨589, true, (398933/1000000)⟩, ⟨145, true, (299709/1000000)⟩, ⟨138, true, (152247/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨356, true, (224367/1000000)⟩, ⟨389, true, (2253/8000)⟩, ⟨358, true, (3241/20000)⟩, ⟨236, true, (38673/250000)⟩, ⟨36, true, (200257/1000000)⟩, ⟨589, true, (398933/1000000)⟩, ⟨145, true, (299709/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨278, true, (480441/1000000)⟩, ⟨15, true, (107291/250000)⟩, ⟨48, true, (16447/40000)⟩, ⟨39, true, (41051/62500)⟩, ⟨35, true, (67617/100000)⟩, ⟨34, true, (508393/1000000)⟩, ⟨135, true, (371017/500000)⟩, ⟨249, true, (375403/500000)⟩, ⟨137, true, (79289/200000)⟩, ⟨167, false, (4041/15625)⟩, ⟨367, true, (117053/1000000)⟩, ⟨467, false, (256629/1000000)⟩, ⟨247, false, (508683/1000000)⟩, ⟨27, true, (38449/200000)⟩, ⟨378, true, (187867/1000000)⟩, ⟨146, false, (47907/125000)⟩, ⟨347, false, (84367/200000)⟩, ⟨469, true, (399747/1000000)⟩, ⟨279, false, (174417/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨468, false, (90037/250000)⟩, ⟨679, true, (14707/125000)⟩, ⟨247, true, (411817/1000000)⟩, ⟨267, true, (1263/10000)⟩, ⟨678, true, (45791/250000)⟩, ⟨567, true, (118131/1000000)⟩, ⟨156, true, (198729/500000)⟩, ⟨345, false, (260111/1000000)⟩, ⟨134, false, (701321/1000000)⟩, ⟨13, true, (213599/500000)⟩, ⟨348, false, (216541/1000000)⟩, ⟨468, true, (9007/40000)⟩, ⟨489, true, (414519/1000000)⟩, ⟨149, true, (30517/100000)⟩, ⟨139, true, (386853/1000000)⟩, ⟨349, false, (702471/1000000)⟩, ⟨148, false, (77147/125000)⟩, ⟨125, true, (53859/100000)⟩, ⟨124, true, (613899/1000000)⟩, ⟨245, true, (95243/250000)⟩, ⟨59, true, (211901/500000)⟩, ⟨49, true, (38463/62500)⟩, ⟨24, true, (163517/500000)⟩, ⟨14, false, (158449/250000)⟩, ⟨123, true, (329599/1000000)⟩, ⟨467, true, (93061/500000)⟩, ⟨456, true, (48743/250000)⟩, ⟨379, true, (152549/1000000)⟩, ⟨689, true, (246871/1000000)⟩, ⟨257, true, (76699/500000)⟩, ⟨146, true, (281753/1000000)⟩, ⟨29, true, (38007/250000)⟩, ⟨56, true, (127751/500000)⟩, ⟨26, true, (70517/500000)⟩, ⟨14, true, (110749/250000)⟩, ⟨127, false, (460757/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨135, false, (170679/200000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨58, false, (86819599653/100000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (476306483/800000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 33, 34, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 83, 84, 92, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 108, [50, 6, 62, 47, 75], ⟨45, true, (345799/1000000)⟩⟩, ⟨.polynomial 123, [59, 41, 42, 40, 69], ⟨148, true, (396993/1000000)⟩⟩, ⟨.polynomial 8, [14, 91, 104, 16, 82], ⟨357, true, (243209/1000000)⟩⟩, ⟨.polynomial 109, [17, 95, 5, 9, 69], ⟨345, true, (73747/500000)⟩⟩, ⟨.polynomial 109, [39, 70, 6, 10, 18], ⟨458, false, (6687/31250)⟩⟩, ⟨.polynomial 52, [42, 11, 14, 101, 75], ⟨14, true, (224721/500000)⟩⟩, ⟨.polynomial 110, [43, 40, 15, 100, 76], ⟨16, true, (24573/100000)⟩⟩, ⟨.polynomial 53, [44, 96, 16, 23, 77], ⟨17, true, (122961/500000)⟩⟩]
def state77 : List Endpoint := [⟨17, true, (122961/500000)⟩, ⟨16, true, (24573/100000)⟩, ⟨14, true, (224721/500000)⟩, ⟨458, false, (6687/31250)⟩, ⟨345, true, (73747/500000)⟩, ⟨357, true, (243209/1000000)⟩, ⟨148, true, (396993/1000000)⟩, ⟨45, true, (345799/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 124, [106, 40, 39, 47, 27], ⟨268, true, (44299/250000)⟩⟩, ⟨.polynomial 116, [107, 38, 40, 34, 28], ⟨269, true, (239373/1000000)⟩⟩, ⟨.polynomial 79, [40, 99, 67, 101, 73], ⟨457, true, (114083/1000000)⟩⟩, ⟨.polynomial 80, [41, 98, 19, 101, 37], ⟨478, true, (118939/500000)⟩⟩, ⟨.polynomial 56, [28, 102, 67, 103, 36], ⟨179, true, (60517/500000)⟩⟩, ⟨.polynomial 111, [102, 42, 46, 0, 30], ⟨579, true, (12199/125000)⟩⟩, ⟨.polynomial 57, [73, 55, 115, 29, 95], ⟨129, true, (29183/200000)⟩⟩, ⟨.polynomial 58, [30, 44, 5, 105, 83], ⟨279, true, (236683/1000000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (236683/1000000)⟩, ⟨129, true, (29183/200000)⟩, ⟨579, true, (12199/125000)⟩, ⟨179, true, (60517/500000)⟩, ⟨478, true, (118939/500000)⟩, ⟨457, true, (114083/1000000)⟩, ⟨269, true, (239373/1000000)⟩, ⟨268, true, (44299/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 117, [110, 118, 34, 25, 32, 76, 99], ⟨167, true, (187693/1000000)⟩⟩, ⟨.polynomial 95, [111, 65, 110, 26, 59, 77, 100], ⟨169, true, (8351/40000)⟩⟩, ⟨.polynomial 125, [65, 10, 24, 39, 64, 120, 91], ⟨47, true, (143613/500000)⟩⟩, ⟨.polynomial 81, [33, 80, 28, 22, 56, 116, 102], ⟨126, true, (246977/1000000)⟩⟩, ⟨.polynomial 82, [70, 114, 118, 57, 123, 72, 56], ⟨26, true, (143723/1000000)⟩⟩, ⟨.polynomial 60, [20, 115, 75, 58, 124, 35, 57], ⟨56, true, (131509/500000)⟩⟩, ⟨.polynomial 118, [101, 58, 21, 29, 114, 59, 36], ⟨48, false, (625121/1000000)⟩⟩, ⟨.polynomial 83, [126, 39, 76, 60, 4, 117, 59], ⟨67, true, (3188/15625)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (3188/15625)⟩, ⟨48, false, (625121/1000000)⟩, ⟨56, true, (131509/500000)⟩, ⟨26, true, (143723/1000000)⟩, ⟨126, true, (246977/1000000)⟩, ⟨47, true, (143613/500000)⟩, ⟨169, true, (8351/40000)⟩, ⟨167, true, (187693/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [127, 66, 49, 61, 73, 118, 60], ⟨69, true, (75281/200000)⟩⟩, ⟨.polynomial 96, [6, 32, 13, 62, 35, 41, 61], ⟨78, true, (100407/200000)⟩⟩, ⟨.polynomial 126, [36, 68, 66, 63, 75, 33, 102], ⟨134, true, (302593/500000)⟩⟩, ⟨.polynomial 97, [37, 120, 67, 31, 76, 54, 103], ⟨346, true, (44891/200000)⟩⟩, ⟨.polynomial 127, [78, 35, 22, 127, 113, 66, 103], ⟨38, true, (65647/500000)⟩⟩, ⟨.polynomial 84, [74, 132, 38, 127, 133, 83, 52], ⟨25, true, (8817/31250)⟩⟩, ⟨.polynomial 98, [134, 55, 15, 133, 131, 128, 53], ⟨29, true, (4843/31250)⟩⟩, ⟨.polynomial 64, [45, 134, 40, 3, 68, 85, 114], ⟨146, true, (14567/50000)⟩⟩]
def state80 : List Endpoint := [⟨146, true, (14567/50000)⟩, ⟨29, true, (4843/31250)⟩, ⟨25, true, (8817/31250)⟩, ⟨38, true, (65647/500000)⟩, ⟨346, true, (44891/200000)⟩, ⟨134, true, (302593/500000)⟩, ⟨78, true, (100407/200000)⟩, ⟨69, true, (75281/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨146, true, (14567/50000)⟩, ⟨29, true, (4843/31250)⟩, ⟨25, true, (8817/31250)⟩, ⟨38, true, (65647/500000)⟩, ⟨346, true, (44891/200000)⟩, ⟨134, true, (302593/500000)⟩, ⟨78, true, (100407/200000)⟩, ⟨69, true, (75281/200000)⟩, ⟨67, true, (3188/15625)⟩, ⟨48, false, (625121/1000000)⟩, ⟨56, true, (131509/500000)⟩, ⟨26, true, (143723/1000000)⟩, ⟨126, true, (246977/1000000)⟩, ⟨169, true, (8351/40000)⟩, ⟨167, true, (187693/1000000)⟩, ⟨279, true, (236683/1000000)⟩, ⟨579, true, (12199/125000)⟩, ⟨179, true, (60517/500000)⟩, ⟨478, true, (118939/500000)⟩, ⟨457, true, (114083/1000000)⟩, ⟨269, true, (239373/1000000)⟩, ⟨268, true, (44299/250000)⟩, ⟨17, true, (122961/500000)⟩, ⟨16, true, (24573/100000)⟩, ⟨14, true, (224721/500000)⟩, ⟨458, false, (6687/31250)⟩, ⟨345, true, (73747/500000)⟩, ⟨357, true, (243209/1000000)⟩, ⟨148, true, (396993/1000000)⟩, ⟨356, true, (224367/1000000)⟩, ⟨389, true, (2253/8000)⟩, ⟨236, true, (38673/250000)⟩, ⟨36, true, (200257/1000000)⟩, ⟨589, true, (398933/1000000)⟩, ⟨145, true, (299709/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨15, true, (107291/250000)⟩, ⟨39, true, (41051/62500)⟩, ⟨34, true, (508393/1000000)⟩, ⟨135, true, (371017/500000)⟩, ⟨249, true, (375403/500000)⟩, ⟨367, true, (117053/1000000)⟩, ⟨247, false, (508683/1000000)⟩, ⟨378, true, (187867/1000000)⟩, ⟨469, true, (399747/1000000)⟩, ⟨368, true, (59247/500000)⟩, ⟨468, false, (90037/250000)⟩, ⟨247, true, (411817/1000000)⟩, ⟨267, true, (1263/10000)⟩, ⟨567, true, (118131/1000000)⟩, ⟨134, false, (701321/1000000)⟩, ⟨13, true, (213599/500000)⟩, ⟨468, true, (9007/40000)⟩, ⟨489, true, (414519/1000000)⟩, ⟨149, true, (30517/100000)⟩, ⟨139, true, (386853/1000000)⟩, ⟨349, false, (702471/1000000)⟩, ⟨148, false, (77147/125000)⟩, ⟨124, true, (613899/1000000)⟩, ⟨245, true, (95243/250000)⟩, ⟨24, true, (163517/500000)⟩, ⟨14, false, (158449/250000)⟩, ⟨379, true, (152549/1000000)⟩, ⟨689, true, (246871/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨49, false, (99560563371/125000000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 41, 43, 45, 46, 47, 50, 52, 54, 57, 59, 60, 62, 63, 65, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 87, 88, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 99, [2, 89, 36, 47, 101, 19, 72], ⟨47, true, (147187/500000)⟩⟩, ⟨.polynomial 128, [4, 89, 31, 0, 38, 19, 76], ⟨347, true, (290557/1000000)⟩⟩, ⟨.polynomial 16, [62, 89, 60, 101, 103, 21, 63], ⟨257, true, (154807/1000000)⟩⟩, ⟨.polynomial 129, [55, 19, 66, 22, 56, 52, 71], ⟨578, true, (21209/100000)⟩⟩, ⟨.polynomial 100, [64, 21, 44, 26, 5, 93, 83], ⟨127, true, (299609/1000000)⟩⟩, ⟨.polynomial 65, [31, 91, 39, 50, 44, 57, 55], ⟨568, true, (308443/1000000)⟩⟩, ⟨.polynomial 66, [34, 97, 41, 50, 99, 19, 56], ⟨689, true, (3967/15625)⟩⟩, ⟨.polynomial 67, [12, 92, 61, 50, 62, 25, 63], ⟨178, true, (146367/500000)⟩⟩]
def state81 : List Endpoint := [⟨178, true, (146367/500000)⟩, ⟨689, true, (3967/15625)⟩, ⟨568, true, (308443/1000000)⟩, ⟨127, true, (299609/1000000)⟩, ⟨578, true, (21209/100000)⟩, ⟨257, true, (154807/1000000)⟩, ⟨347, true, (290557/1000000)⟩, ⟨47, true, (147187/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 68, [46, 25, 32, 70, 59, 96, 58], ⟨79, true, (242149/1000000)⟩⟩, ⟨.polynomial 18, [14, 94, 44, 97, 102, 26, 66], ⟨379, true, (77657/500000)⟩⟩, ⟨.polynomial 101, [69, 3, 104, 63, 105, 43, 80], ⟨456, true, (201927/1000000)⟩⟩, ⟨.polynomial 102, [106, 96, 59, 64, 58, 4, 81], ⟨467, true, (193941/1000000)⟩⟩, ⟨.polynomial 103, [114, 95, 63], ⟨123, true, (335083/1000000)⟩⟩, ⟨.polynomial 119, [73, 96, 87], ⟨14, false, (629579/1000000)⟩⟩, ⟨.polynomial 85, [25, 114, 109], ⟨24, true, (329723/1000000)⟩⟩, ⟨.polynomial 20, [47, 115, 19], ⟨34, true, (32357/62500)⟩⟩]
def state82 : List Endpoint := [⟨34, true, (32357/62500)⟩, ⟨24, true, (329723/1000000)⟩, ⟨14, false, (629579/1000000)⟩, ⟨123, true, (335083/1000000)⟩, ⟨467, true, (193941/1000000)⟩, ⟨456, true, (201927/1000000)⟩, ⟨379, true, (77657/500000)⟩, ⟨79, true, (242149/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 113, [48, 26, 45], ⟨35, true, (343821/500000)⟩⟩, ⟨.polynomial 69, [16, 8, 105], ⟨49, true, (629523/1000000)⟩⟩, ⟨.polynomial 21, [117, 40, 105], ⟨15, true, (215961/500000)⟩⟩, ⟨.polynomial 70, [29, 116, 13], ⟨58, true, (664461/1000000)⟩⟩, ⟨.polynomial 87, [119, 11, 36], ⟨59, true, (432741/1000000)⟩⟩, ⟨.polynomial 104, [52, 69, 62], ⟨237, true, (79609/200000)⟩⟩, ⟨.polynomial 72, [117, 116, 11], ⟨245, true, (387927/1000000)⟩⟩, ⟨.polynomial 105, [20, 18, 110], ⟨125, true, (68427/125000)⟩⟩]
def state83 : List Endpoint := [⟨125, true, (68427/125000)⟩, ⟨245, true, (387927/1000000)⟩, ⟨237, true, (79609/200000)⟩, ⟨59, true, (432741/1000000)⟩, ⟨58, true, (664461/1000000)⟩, ⟨15, true, (215961/500000)⟩, ⟨49, true, (629523/1000000)⟩, ⟨35, true, (343821/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨125, true, (68427/125000)⟩, ⟨245, true, (387927/1000000)⟩, ⟨237, true, (79609/200000)⟩, ⟨59, true, (432741/1000000)⟩, ⟨58, true, (664461/1000000)⟩, ⟨15, true, (215961/500000)⟩, ⟨49, true, (629523/1000000)⟩, ⟨35, true, (343821/500000)⟩, ⟨34, true, (32357/62500)⟩, ⟨24, true, (329723/1000000)⟩, ⟨14, false, (629579/1000000)⟩, ⟨123, true, (335083/1000000)⟩, ⟨467, true, (193941/1000000)⟩, ⟨456, true, (201927/1000000)⟩, ⟨379, true, (77657/500000)⟩, ⟨79, true, (242149/1000000)⟩, ⟨178, true, (146367/500000)⟩, ⟨689, true, (3967/15625)⟩, ⟨578, true, (21209/100000)⟩, ⟨347, true, (290557/1000000)⟩, ⟨146, true, (14567/50000)⟩, ⟨346, true, (44891/200000)⟩, ⟨78, true, (100407/200000)⟩, ⟨69, true, (75281/200000)⟩, ⟨67, true, (3188/15625)⟩, ⟨48, false, (625121/1000000)⟩, ⟨56, true, (131509/500000)⟩, ⟨26, true, (143723/1000000)⟩, ⟨126, true, (246977/1000000)⟩, ⟨169, true, (8351/40000)⟩, ⟨167, true, (187693/1000000)⟩, ⟨279, true, (236683/1000000)⟩, ⟨579, true, (12199/125000)⟩, ⟨179, true, (60517/500000)⟩, ⟨478, true, (118939/500000)⟩, ⟨457, true, (114083/1000000)⟩, ⟨269, true, (239373/1000000)⟩, ⟨268, true, (44299/250000)⟩, ⟨17, true, (122961/500000)⟩, ⟨16, true, (24573/100000)⟩, ⟨458, false, (6687/31250)⟩, ⟨345, true, (73747/500000)⟩, ⟨357, true, (243209/1000000)⟩, ⟨389, true, (2253/8000)⟩, ⟨36, true, (200257/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨135, true, (371017/500000)⟩, ⟨249, true, (375403/500000)⟩, ⟨367, true, (117053/1000000)⟩, ⟨247, false, (508683/1000000)⟩, ⟨378, true, (187867/1000000)⟩, ⟨368, true, (59247/500000)⟩, ⟨468, false, (90037/250000)⟩, ⟨134, false, (701321/1000000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨149, false, (778389021/2000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨128, false, (11105063803/15625000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨39, false, (784630218113/1000000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 24, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 54, 56, 59, 63, 64, 65, 66, 67, 69, 70, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 121, [21, 81, 20], ⟨134, true, (121759/200000)⟩⟩, ⟨.polynomial 121, [54, 82, 21], ⟨346, false, (316981/1000000)⟩⟩, ⟨.polynomial 88, [0, 82, 60], ⟨349, false, (345633/500000)⟩⟩, ⟨.polynomial 22, [22, 17, 80], ⟨349, true, (538871/1000000)⟩⟩, ⟨.polynomial 130, [85, 52, 34], ⟨137, true, (198873/500000)⟩⟩, ⟨.polynomial 24, [86, 85, 34], ⟨139, true, (15791/40000)⟩⟩, ⟨.polynomial 25, [41, 84, 82], ⟨145, true, (300083/1000000)⟩⟩, ⟨.polynomial 74, [85, 84, 40], ⟨149, true, (153517/500000)⟩⟩]
def state84 : List Endpoint := [⟨149, true, (153517/500000)⟩, ⟨145, true, (300083/1000000)⟩, ⟨139, true, (15791/40000)⟩, ⟨137, true, (198873/500000)⟩, ⟨349, true, (538871/1000000)⟩, ⟨349, false, (345633/500000)⟩, ⟨346, false, (316981/1000000)⟩, ⟨134, true, (121759/200000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 131, [60, 66, 25], ⟨489, false, (114709/200000)⟩⟩, ⟨.polynomial 26, [43, 86, 83], ⟨489, true, (211939/500000)⟩⟩, ⟨.polynomial 75, [86, 28, 26], ⟨158, true, (9341/15625)⟩⟩, ⟨.polynomial 28, [1, 69], ⟨468, true, (230259/1000000)⟩⟩, ⟨.polynomial 114, [52], ⟨348, false, (6687/31250)⟩⟩, ⟨.polynomial 30, [18], ⟨13, true, (215961/500000)⟩⟩, ⟨.polynomial 31, [7], ⟨134, false, (699917/1000000)⟩⟩, ⟨.polynomial 32, [56], ⟨135, false, (426253/500000)⟩⟩]
def state85 : List Endpoint := [⟨135, false, (426253/500000)⟩, ⟨134, false, (699917/1000000)⟩, ⟨13, true, (215961/500000)⟩, ⟨348, false, (6687/31250)⟩, ⟨468, true, (230259/1000000)⟩, ⟨158, true, (9341/15625)⟩, ⟨489, true, (211939/500000)⟩, ⟨489, false, (114709/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 32, [62], ⟨345, false, (128983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [88, 38, 106, 61, 22, 63, 10], ⟨156, true, (100371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [89, 39, 107, 62, 106, 60, 53], ⟨567, true, (119093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [88, 99, 42, 63, 41, 69, 93], ⟨678, true, (186991/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 96, 58, 108, 47, 103, 48], ⟨267, true, (16013/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [89, 97, 59, 109, 28, 67], ⟨357, true, (245177/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [90, 98, 60, 110, 8, 6], ⟨137, false, (12151/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [91, 99, 61, 111, 27, 12], ⟨578, true, (216471/1000000)⟩⟩]
def state86 : List Endpoint := [⟨578, true, (216471/1000000)⟩, ⟨137, false, (12151/25000)⟩, ⟨357, true, (245177/1000000)⟩, ⟨267, true, (16013/125000)⟩, ⟨678, true, (186991/1000000)⟩, ⟨567, true, (119093/1000000)⟩, ⟨156, true, (100371/250000)⟩, ⟨345, false, (128983/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [91, 56, 39, 112, 33, 25, 71], ⟨247, true, (41701/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [91, 100, 111, 64, 40, 58, 99], ⟨679, true, (11893/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, false⟩, [91, 43, 49, 112, 51, 17], ⟨468, false, (17379/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,4, true⟩, [76, 39, 6, 111, 76], ⟨246, false, (93319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [91, 105, 59, 3, 91], ⟨279, false, (343641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 6,9, false⟩, [92, 106, 60, 4, 65, 87], ⟨679, false, (16203/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [91, 105, 67, 58, 77, 22, 20], ⟨469, true, (202853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [16, 51, 112, 52, 39, 17], ⟨36, true, (103651/500000)⟩⟩]
def state87 : List Endpoint := [⟨36, true, (103651/500000)⟩, ⟨469, true, (202853/500000)⟩, ⟨679, false, (16203/100000)⟩, ⟨279, false, (343641/1000000)⟩, ⟨246, false, (93319/500000)⟩, ⟨468, false, (17379/50000)⟩, ⟨679, true, (11893/100000)⟩, ⟨247, true, (41701/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [29, 109, 46, 51, 26, 24], ⟨179, true, (24419/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [17, 109, 28, 11, 19, 38], ⟨17, true, (62159/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [18, 110, 29, 12, 17, 19], ⟨347, false, (208683/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 65, 83, 116, 46, 37], ⟨236, true, (7843/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 66, 84, 117, 21, 114], ⟨146, false, (189819/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [96, 4, 114, 115, 119, 82, 80], ⟨378, true, (18861/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [96, 12, 115, 50, 10, 101], ⟨247, false, (100727/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [97, 13, 116, 51, 97], ⟨467, false, (51071/200000)⟩⟩]
def state88 : List Endpoint := [⟨467, false, (51071/200000)⟩, ⟨247, false, (100727/200000)⟩, ⟨378, true, (18861/100000)⟩, ⟨146, false, (189819/500000)⟩, ⟨236, true, (7843/50000)⟩, ⟨347, false, (208683/500000)⟩, ⟨17, true, (62159/250000)⟩, ⟨179, true, (24419/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨467, false, (51071/200000)⟩, ⟨247, false, (100727/200000)⟩, ⟨378, true, (18861/100000)⟩, ⟨146, false, (189819/500000)⟩, ⟨236, true, (7843/50000)⟩, ⟨347, false, (208683/500000)⟩, ⟨17, true, (62159/250000)⟩, ⟨179, true, (24419/200000)⟩, ⟨36, true, (103651/500000)⟩, ⟨469, true, (202853/500000)⟩, ⟨679, false, (16203/100000)⟩, ⟨279, false, (343641/1000000)⟩, ⟨468, false, (17379/50000)⟩, ⟨679, true, (11893/100000)⟩, ⟨247, true, (41701/100000)⟩, ⟨578, true, (216471/1000000)⟩, ⟨267, true, (16013/125000)⟩, ⟨678, true, (186991/1000000)⟩, ⟨567, true, (119093/1000000)⟩, ⟨156, true, (100371/250000)⟩, ⟨345, false, (128983/500000)⟩, ⟨135, false, (426253/500000)⟩, ⟨134, false, (699917/1000000)⟩, ⟨13, true, (215961/500000)⟩, ⟨348, false, (6687/31250)⟩, ⟨468, true, (230259/1000000)⟩, ⟨489, true, (211939/500000)⟩, ⟨489, false, (114709/200000)⟩, ⟨145, true, (300083/1000000)⟩, ⟨139, true, (15791/40000)⟩, ⟨349, true, (538871/1000000)⟩, ⟨349, false, (345633/500000)⟩, ⟨134, true, (121759/200000)⟩, ⟨125, true, (68427/125000)⟩, ⟨245, true, (387927/1000000)⟩, ⟨59, true, (432741/1000000)⟩, ⟨49, true, (629523/1000000)⟩, ⟨24, true, (329723/1000000)⟩, ⟨14, false, (629579/1000000)⟩, ⟨123, true, (335083/1000000)⟩, ⟨467, true, (193941/1000000)⟩, ⟨456, true, (201927/1000000)⟩, ⟨379, true, (77657/500000)⟩, ⟨689, true, (3967/15625)⟩, ⟨146, true, (14567/50000)⟩, ⟨346, true, (44891/200000)⟩, ⟨69, true, (75281/200000)⟩, ⟨67, true, (3188/15625)⟩, ⟨56, true, (131509/500000)⟩, ⟨26, true, (143723/1000000)⟩, ⟨126, true, (246977/1000000)⟩, ⟨167, true, (187693/1000000)⟩, ⟨579, true, (12199/125000)⟩, ⟨478, true, (118939/500000)⟩, ⟨268, true, (44299/250000)⟩, ⟨345, true, (73747/500000)⟩, ⟨138, true, (152247/500000)⟩, ⟨135, true, (371017/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨589, false, (628841728097/1000000000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 41, 43, 46, 49, 50, 51, 52, 53, 54, 57, 60, 61, 63, 64, 66, 67, 68, 70, 72, 74, 77, 81, 85, 86, 91, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [27, 76, 79, 53, 45, 58, 82], ⟨367, true, (118449/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [63, 52, 19, 79, 29, 42], ⟨457, true, (58027/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [64, 53, 20, 80, 64], ⟨167, false, (128831/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 79, 55, 18, 60, 59, 32], ⟨137, true, (10007/25000)⟩⟩, ⟨.polynomial 35, [3, 22], ⟨135, true, (93049/125000)⟩⟩, ⟨.polynomial 36, [13, 96, 50], ⟨34, true, (524757/1000000)⟩⟩, ⟨.polynomial 106, [14, 53, 5], ⟨37, true, (529783/1000000)⟩⟩, ⟨.polynomial 122, [15, 53, 89], ⟨39, true, (676707/1000000)⟩⟩]
def state89 : List Endpoint := [⟨39, true, (676707/1000000)⟩, ⟨37, true, (529783/1000000)⟩, ⟨34, true, (524757/1000000)⟩, ⟨135, true, (93049/125000)⟩, ⟨137, true, (10007/25000)⟩, ⟨167, false, (128831/500000)⟩, ⟨457, true, (58027/500000)⟩, ⟨367, true, (118449/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 37, [99, 96, 33], ⟨48, true, (416259/1000000)⟩⟩, ⟨.polynomial 1, [99, 15, 87], ⟨15, true, (108659/250000)⟩⟩, ⟨.polynomial 89, [14, 26, 9], ⟨237, true, (403413/1000000)⟩⟩, ⟨.polynomial 132, [77, 97, 20], ⟨269, false, (70989/200000)⟩⟩, ⟨.polynomial 77, [28, 66, 29], ⟨278, true, (492291/1000000)⟩⟩, ⟨.polynomial 43, [11, 93, 91], ⟨145, true, (151027/500000)⟩⟩, ⟨.polynomial 44, [94, 93, 21], ⟨149, true, (61619/200000)⟩⟩, ⟨.polynomial 133, [55, 94, 28], ⟨469, true, (405871/1000000)⟩⟩]
def state90 : List Endpoint := [⟨469, true, (405871/1000000)⟩, ⟨149, true, (61619/200000)⟩, ⟨145, true, (151027/500000)⟩, ⟨278, true, (492291/1000000)⟩, ⟨269, false, (70989/200000)⟩, ⟨237, true, (403413/1000000)⟩, ⟨15, true, (108659/250000)⟩, ⟨48, true, (416259/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 134, [10, 99, 39, 61, 38], ⟨36, true, (104119/500000)⟩⟩, ⟨.polynomial 107, [72, 73, 101, 12, 39], ⟨358, true, (6523/40000)⟩⟩, ⟨.polynomial 48, [102, 47, 48, 74, 40], ⟨389, true, (143443/500000)⟩⟩, ⟨.polynomial 123, [63, 45, 4, 44, 82], ⟨148, true, (208047/500000)⟩⟩, ⟨.polynomial 135, [10, 61, 68, 6, 82], ⟨45, true, (22247/62500)⟩⟩, ⟨.polynomial 109, [16, 102, 3, 7, 82], ⟨345, true, (74317/500000)⟩⟩, ⟨.polynomial 109, [42, 83, 4, 8, 17], ⟨458, false, (210083/1000000)⟩⟩, ⟨.polynomial 136, [9, 41, 64, 101, 85], ⟨457, true, (116553/1000000)⟩⟩]
def state91 : List Endpoint := [⟨457, true, (116553/1000000)⟩, ⟨458, false, (210083/1000000)⟩, ⟨345, true, (74317/500000)⟩, ⟨45, true, (22247/62500)⟩, ⟨148, true, (208047/500000)⟩, ⟨389, true, (143443/500000)⟩, ⟨358, true, (6523/40000)⟩, ⟨36, true, (104119/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 52, [47, 10, 14, 56, 45], ⟨14, true, (463419/1000000)⟩⟩, ⟨.polynomial 110, [48, 44, 15, 108, 46], ⟨16, true, (125413/500000)⟩⟩, ⟨.polynomial 53, [49, 104, 16, 22, 47], ⟨17, true, (125597/500000)⟩⟩, ⟨.polynomial 137, [77, 26, 43, 110, 24], ⟨236, true, (79887/500000)⟩⟩, ⟨.polynomial 124, [114, 45, 44, 53, 28], ⟨268, true, (36723/200000)⟩⟩, ⟨.polynomial 116, [115, 42, 45, 13, 29], ⟨269, true, (246927/1000000)⟩⟩, ⟨.polynomial 138, [19, 109, 44, 72, 35], ⟨279, true, (15317/62500)⟩⟩, ⟨.polynomial 80, [45, 107, 18, 110, 42], ⟨478, true, (49217/200000)⟩⟩]
def state92 : List Endpoint := [⟨478, true, (49217/200000)⟩, ⟨279, true, (15317/62500)⟩, ⟨269, true, (246927/1000000)⟩, ⟨268, true, (36723/200000)⟩, ⟨236, true, (79887/500000)⟩, ⟨17, true, (125597/500000)⟩, ⟨16, true, (125413/500000)⟩, ⟨14, true, (463419/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 56, [28, 111, 74, 112, 37], ⟨179, true, (619/5000)⟩⟩, ⟨.polynomial 111, [111, 46, 51, 0, 30], ⟨579, true, (100147/1000000)⟩⟩, ⟨.polynomial 139, [63, 60, 15, 19, 65], ⟨189, true, (23121/62500)⟩⟩, ⟨.polynomial 117, [118, 125, 34, 25, 31, 83, 107], ⟨167, true, (48457/250000)⟩⟩, ⟨.polynomial 95, [119, 71, 118, 26, 65, 84, 108], ⟨169, true, (108097/500000)⟩⟩, ⟨.polynomial 59, [15, 10, 23, 30, 69, 127, 58], ⟨47, true, (148959/500000)⟩⟩, ⟨.polynomial 140, [60, 106, 94, 74, 122, 127, 30], ⟨148, false, (598707/1000000)⟩⟩, ⟨.polynomial 81, [34, 88, 29, 11, 62, 124, 111], ⟨126, true, (15863/62500)⟩⟩]
def state93 : List Endpoint := [⟨126, true, (15863/62500)⟩, ⟨148, false, (598707/1000000)⟩, ⟨47, true, (148959/500000)⟩, ⟨169, true, (108097/500000)⟩, ⟨167, true, (48457/250000)⟩, ⟨189, true, (23121/62500)⟩, ⟨579, true, (100147/1000000)⟩, ⟨179, true, (619/5000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨126, true, (15863/62500)⟩, ⟨148, false, (598707/1000000)⟩, ⟨47, true, (148959/500000)⟩, ⟨169, true, (108097/500000)⟩, ⟨167, true, (48457/250000)⟩, ⟨189, true, (23121/62500)⟩, ⟨579, true, (100147/1000000)⟩, ⟨179, true, (619/5000)⟩, ⟨478, true, (49217/200000)⟩, ⟨279, true, (15317/62500)⟩, ⟨269, true, (246927/1000000)⟩, ⟨268, true, (36723/200000)⟩, ⟨236, true, (79887/500000)⟩, ⟨17, true, (125597/500000)⟩, ⟨16, true, (125413/500000)⟩, ⟨14, true, (463419/1000000)⟩, ⟨457, true, (116553/1000000)⟩, ⟨458, false, (210083/1000000)⟩, ⟨345, true, (74317/500000)⟩, ⟨45, true, (22247/62500)⟩, ⟨148, true, (208047/500000)⟩, ⟨389, true, (143443/500000)⟩, ⟨36, true, (104119/500000)⟩, ⟨469, true, (405871/1000000)⟩, ⟨149, true, (61619/200000)⟩, ⟨145, true, (151027/500000)⟩, ⟨269, false, (70989/200000)⟩, ⟨15, true, (108659/250000)⟩, ⟨48, true, (416259/1000000)⟩, ⟨39, true, (676707/1000000)⟩, ⟨34, true, (524757/1000000)⟩, ⟨135, true, (93049/125000)⟩, ⟨137, true, (10007/25000)⟩, ⟨367, true, (118449/1000000)⟩, ⟨247, false, (100727/200000)⟩, ⟨378, true, (18861/100000)⟩, ⟨146, false, (189819/500000)⟩, ⟨679, false, (16203/100000)⟩, ⟨468, false, (17379/50000)⟩, ⟨247, true, (41701/100000)⟩, ⟨267, true, (16013/125000)⟩, ⟨567, true, (119093/1000000)⟩, ⟨134, false, (699917/1000000)⟩, ⟨13, true, (215961/500000)⟩, ⟨348, false, (6687/31250)⟩, ⟨468, true, (230259/1000000)⟩, ⟨489, true, (211939/500000)⟩, ⟨139, true, (15791/40000)⟩, ⟨349, false, (345633/500000)⟩, ⟨125, true, (68427/125000)⟩, ⟨245, true, (387927/1000000)⟩, ⟨49, true, (629523/1000000)⟩, ⟨24, true, (329723/1000000)⟩, ⟨14, false, (629579/1000000)⟩, ⟨123, true, (335083/1000000)⟩, ⟨467, true, (193941/1000000)⟩, ⟨456, true, (201927/1000000)⟩, ⟨379, true, (77657/500000)⟩, ⟨689, true, (3967/15625)⟩, ⟨138, true, (152247/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 39, 41, 42, 43, 50, 52, 54, 56, 58, 62, 63, 64, 65, 66, 69, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 82, [52, 84, 87, 43, 92, 54, 42], ⟨26, true, (5829/40000)⟩⟩, ⟨.polynomial 60, [20, 85, 57, 44, 93, 32, 43], ⟨56, true, (54163/200000)⟩⟩, ⟨.polynomial 83, [94, 34, 57, 45, 4, 86, 44], ⟨67, true, (212453/1000000)⟩⟩, ⟨.polynomial 61, [95, 50, 26, 46, 54, 87, 45], ⟨69, true, (193283/500000)⟩⟩, ⟨.polynomial 126, [73, 46, 50, 47, 55, 63, 51], ⟨48, false, (584423/1000000)⟩⟩, ⟨.polynomial 126, [33, 52, 51, 48, 56, 64, 47], ⟨89, true, (770229/1000000)⟩⟩, ⟨.polynomial 126, [34, 53, 52, 49, 57, 65, 75], ⟨134, true, (77897/125000)⟩⟩, ⟨.polynomial 97, [35, 90, 53, 29, 58, 67, 76], ⟨346, true, (58253/250000)⟩⟩]
def state94 : List Endpoint := [⟨346, true, (58253/250000)⟩, ⟨134, true, (77897/125000)⟩, ⟨89, true, (770229/1000000)⟩, ⟨48, false, (584423/1000000)⟩, ⟨69, true, (193283/500000)⟩, ⟨67, true, (212453/1000000)⟩, ⟨56, true, (54163/200000)⟩, ⟨26, true, (5829/40000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 127, [60, 67, 23, 96, 83, 52, 76], ⟨38, true, (134653/1000000)⟩⟩, ⟨.polynomial 84, [58, 101, 36, 96, 102, 65, 45], ⟨25, true, (290039/1000000)⟩⟩, ⟨.polynomial 99, [0, 91, 37, 49, 103, 26, 76], ⟨47, true, (301919/1000000)⟩⟩, ⟨.polynomial 128, [2, 91, 32, 0, 40, 19, 80], ⟨347, true, (3071/10000)⟩⟩, ⟨.polynomial 141, [42, 91, 5, 103, 55, 28, 65], ⟨357, true, (249531/1000000)⟩⟩, ⟨.polynomial 129, [58, 19, 71, 29, 59, 54, 77], ⟨578, true, (44141/200000)⟩⟩, ⟨.polynomial 65, [32, 92, 39, 74, 45, 59, 56], ⟨568, true, (4934/15625)⟩⟩, ⟨.polynomial 66, [35, 98, 74, 38, 100, 18, 57], ⟨689, true, (52117/200000)⟩⟩]
def state95 : List Endpoint := [⟨689, true, (52117/200000)⟩, ⟨568, true, (4934/15625)⟩, ⟨578, true, (44141/200000)⟩, ⟨357, true, (249531/1000000)⟩, ⟨347, true, (3071/10000)⟩, ⟨47, true, (301919/1000000)⟩, ⟨25, true, (290039/1000000)⟩, ⟨38, true, (134653/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 67, [9, 93, 40, 51, 63, 24, 64], ⟨178, true, (154219/500000)⟩⟩, ⟨.polynomial 68, [47, 24, 32, 74, 60, 97, 59], ⟨79, true, (253043/1000000)⟩⟩, ⟨.polynomial 18, [11, 95, 77, 98, 103, 25, 19], ⟨379, true, (163329/1000000)⟩⟩, ⟨.polynomial 142, [34, 3, 33, 65, 111, 24, 88], ⟨146, true, (60453/200000)⟩⟩, ⟨.polynomial 19, [47, 97, 99, 14, 111, 25, 81], ⟨589, true, (411047/1000000)⟩⟩, ⟨.polynomial 101, [71, 5, 107, 67, 108, 0, 86], ⟨456, true, (104689/500000)⟩⟩, ⟨.polynomial 102, [109, 99, 62, 68, 61, 6, 87], ⟨467, true, (201037/1000000)⟩⟩, ⟨.polynomial 103, [117, 98, 66], ⟨123, true, (339807/1000000)⟩⟩]
def state96 : List Endpoint := [⟨123, true, (339807/1000000)⟩, ⟨467, true, (201037/1000000)⟩, ⟨456, true, (104689/500000)⟩, ⟨589, true, (411047/1000000)⟩, ⟨146, true, (60453/200000)⟩, ⟨379, true, (163329/1000000)⟩, ⟨79, true, (253043/1000000)⟩, ⟨178, true, (154219/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨123, true, (339807/1000000)⟩, ⟨467, true, (201037/1000000)⟩, ⟨456, true, (104689/500000)⟩, ⟨146, true, (60453/200000)⟩, ⟨379, true, (163329/1000000)⟩, ⟨79, true, (253043/1000000)⟩, ⟨178, true, (154219/500000)⟩, ⟨689, true, (52117/200000)⟩, ⟨568, true, (4934/15625)⟩, ⟨578, true, (44141/200000)⟩, ⟨357, true, (249531/1000000)⟩, ⟨347, true, (3071/10000)⟩, ⟨47, true, (301919/1000000)⟩, ⟨346, true, (58253/250000)⟩, ⟨48, false, (584423/1000000)⟩, ⟨69, true, (193283/500000)⟩, ⟨67, true, (212453/1000000)⟩, ⟨56, true, (54163/200000)⟩, ⟨26, true, (5829/40000)⟩, ⟨126, true, (15863/62500)⟩, ⟨169, true, (108097/500000)⟩, ⟨167, true, (48457/250000)⟩, ⟨579, true, (100147/1000000)⟩, ⟨179, true, (619/5000)⟩, ⟨478, true, (49217/200000)⟩, ⟨279, true, (15317/62500)⟩, ⟨269, true, (246927/1000000)⟩, ⟨268, true, (36723/200000)⟩, ⟨236, true, (79887/500000)⟩, ⟨17, true, (125597/500000)⟩, ⟨16, true, (125413/500000)⟩, ⟨457, true, (116553/1000000)⟩, ⟨458, false, (210083/1000000)⟩, ⟨345, true, (74317/500000)⟩, ⟨36, true, (104119/500000)⟩, ⟨269, false, (70989/200000)⟩, ⟨135, true, (93049/125000)⟩, ⟨367, true, (118449/1000000)⟩, ⟨247, false, (100727/200000)⟩, ⟨679, false, (16203/100000)⟩, ⟨468, false, (17379/50000)⟩, ⟨267, true, (16013/125000)⟩, ⟨134, false, (699917/1000000)⟩, ⟨24, true, (329723/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨18, false, (635463/1000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨15, false, (108460189377/200000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨34, false, (34858261221/50000000000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 46, 50, 55, 57, 58, 61, 62, 64, 66, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 119, [43, 60, 53], ⟨14, false, (62689/100000)⟩⟩, ⟨.polynomial 85, [19, 78, 73], ⟨24, true, (13269/40000)⟩⟩, ⟨.polynomial 143, [20, 17, 37], ⟨29, true, (88673/500000)⟩⟩, ⟨.polynomial 20, [37, 80, 16], ⟨34, true, (2137/4000)⟩⟩, ⟨.polynomial 69, [16, 9, 69], ⟨49, true, (323981/500000)⟩⟩, ⟨.polynomial 21, [81, 34, 69], ⟨15, true, (218597/500000)⟩⟩, ⟨.polynomial 70, [23, 80, 14], ⟨58, true, (679591/1000000)⟩⟩, ⟨.polynomial 87, [83, 12, 29], ⟨59, true, (44619/100000)⟩⟩]
def state97 : List Endpoint := [⟨59, true, (44619/100000)⟩, ⟨58, true, (679591/1000000)⟩, ⟨15, true, (218597/500000)⟩, ⟨49, true, (323981/500000)⟩, ⟨34, true, (2137/4000)⟩, ⟨29, true, (88673/500000)⟩, ⟨24, true, (13269/40000)⟩, ⟨14, false, (62689/100000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 104, [36, 49, 45], ⟨237, true, (406327/1000000)⟩⟩, ⟨.polynomial 144, [37, 35, 77], ⟨239, true, (499701/1000000)⟩⟩, ⟨.polynomial 72, [82, 81, 12], ⟨245, true, (197689/500000)⟩⟩, ⟨.polynomial 120, [83, 30, 14], ⟨124, true, (649073/1000000)⟩⟩, ⟨.polynomial 145, [84, 53, 13], ⟨247, true, (422141/1000000)⟩⟩, ⟨.polynomial 146, [0, 38, 78], ⟨249, true, (760213/1000000)⟩⟩, ⟨.polynomial 121, [27, 83, 17], ⟨134, true, (628277/1000000)⟩⟩, ⟨.polynomial 121, [57, 84, 18], ⟨346, false, (76163/250000)⟩⟩]
def state98 : List Endpoint := [⟨346, false, (76163/250000)⟩, ⟨134, true, (628277/1000000)⟩, ⟨249, true, (760213/1000000)⟩, ⟨247, true, (422141/1000000)⟩, ⟨124, true, (649073/1000000)⟩, ⟨245, true, (197689/500000)⟩, ⟨239, true, (499701/1000000)⟩, ⟨237, true, (406327/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 88, [0, 84, 65], ⟨349, false, (678937/1000000)⟩⟩, ⟨.polynomial 22, [28, 21, 82], ⟨349, true, (563429/1000000)⟩⟩, ⟨.polynomial 130, [87, 55, 39], ⟨137, true, (405277/1000000)⟩⟩, ⟨.polynomial 24, [88, 87, 39], ⟨139, true, (201097/500000)⟩⟩, ⟨.polynomial 25, [51, 86, 84], ⟨145, true, (302553/1000000)⟩⟩, ⟨.polynomial 74, [87, 86, 44], ⟨149, true, (1549/5000)⟩⟩, ⟨.polynomial 131, [62, 71, 29], ⟨489, false, (13857/25000)⟩⟩, ⟨.polynomial 26, [47, 88, 85], ⟨489, true, (86417/200000)⟩⟩]
def state99 : List Endpoint := [⟨489, true, (86417/200000)⟩, ⟨489, false, (13857/25000)⟩, ⟨149, true, (1549/5000)⟩, ⟨145, true, (302553/1000000)⟩, ⟨139, true, (201097/500000)⟩, ⟨137, true, (405277/1000000)⟩, ⟨349, true, (563429/1000000)⟩, ⟨349, false, (678937/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 75, [88, 33, 30], ⟨158, true, (622143/1000000)⟩⟩, ⟨.polynomial 147, [64, 32, 87], ⟨678, true, (38311/200000)⟩⟩, ⟨.polynomial 28, [2, 75], ⟨468, true, (117359/500000)⟩⟩, ⟨.polynomial 114, [59], ⟨348, false, (210083/1000000)⟩⟩, ⟨.polynomial 30, [22], ⟨13, true, (218597/500000)⟩⟩, ⟨.polynomial 31, [8], ⟨134, false, (697447/1000000)⟩⟩, ⟨.polynomial 31, [15], ⟨145, false, (371723/1000000)⟩⟩, ⟨.polynomial 32, [64], ⟨135, false, (425683/500000)⟩⟩]
def state100 : List Endpoint := [⟨135, false, (425683/500000)⟩, ⟨145, false, (371723/1000000)⟩, ⟨134, false, (697447/1000000)⟩, ⟨13, true, (218597/500000)⟩, ⟨348, false, (210083/1000000)⟩, ⟨468, true, (117359/500000)⟩, ⟨678, true, (38311/200000)⟩, ⟨158, true, (622143/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 32, [68], ⟨345, false, (31951/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [92, 46, 110, 67, 109, 43, 64], ⟨567, true, (24183/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 98, 63, 110, 52, 105, 53], ⟨267, true, (129619/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [92, 99, 64, 111, 6, 3], ⟨137, false, (484387/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [93, 100, 65, 112, 29, 11], ⟨578, true, (55809/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [92, 100, 111, 67, 42, 60, 99], ⟨679, true, (120929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, false⟩, [92, 45, 53, 112, 52, 15], ⟨468, false, (32003/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [77, 40, 4, 111, 89, 15, 101], ⟨689, false, (347939/1000000)⟩⟩]
def state101 : List Endpoint := [⟨689, false, (347939/1000000)⟩, ⟨468, false, (32003/100000)⟩, ⟨679, true, (120929/1000000)⟩, ⟨578, true, (55809/250000)⟩, ⟨137, false, (484387/1000000)⟩, ⟨267, true, (129619/1000000)⟩, ⟨567, true, (24183/200000)⟩, ⟨345, false, (31951/125000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨689, false, (347939/1000000)⟩, ⟨468, false, (32003/100000)⟩, ⟨679, true, (120929/1000000)⟩, ⟨578, true, (55809/250000)⟩, ⟨137, false, (484387/1000000)⟩, ⟨267, true, (129619/1000000)⟩, ⟨567, true, (24183/200000)⟩, ⟨345, false, (31951/125000)⟩, ⟨135, false, (425683/500000)⟩, ⟨145, false, (371723/1000000)⟩, ⟨134, false, (697447/1000000)⟩, ⟨13, true, (218597/500000)⟩, ⟨348, false, (210083/1000000)⟩, ⟨468, true, (117359/500000)⟩, ⟨678, true, (38311/200000)⟩, ⟨489, true, (86417/200000)⟩, ⟨489, false, (13857/25000)⟩, ⟨149, true, (1549/5000)⟩, ⟨145, true, (302553/1000000)⟩, ⟨139, true, (201097/500000)⟩, ⟨137, true, (405277/1000000)⟩, ⟨349, true, (563429/1000000)⟩, ⟨349, false, (678937/1000000)⟩, ⟨134, true, (628277/1000000)⟩, ⟨249, true, (760213/1000000)⟩, ⟨124, true, (649073/1000000)⟩, ⟨245, true, (197689/500000)⟩, ⟨239, true, (499701/1000000)⟩, ⟨237, true, (406327/1000000)⟩, ⟨59, true, (44619/100000)⟩, ⟨15, true, (218597/500000)⟩, ⟨49, true, (323981/500000)⟩, ⟨34, true, (2137/4000)⟩, ⟨29, true, (88673/500000)⟩, ⟨24, true, (13269/40000)⟩, ⟨14, false, (62689/100000)⟩, ⟨123, true, (339807/1000000)⟩, ⟨467, true, (201037/1000000)⟩, ⟨456, true, (104689/500000)⟩, ⟨146, true, (60453/200000)⟩, ⟨379, true, (163329/1000000)⟩, ⟨357, true, (249531/1000000)⟩, ⟨347, true, (3071/10000)⟩, ⟨346, true, (58253/250000)⟩, ⟨69, true, (193283/500000)⟩, ⟨67, true, (212453/1000000)⟩, ⟨56, true, (54163/200000)⟩, ⟨26, true, (5829/40000)⟩, ⟨126, true, (15863/62500)⟩, ⟨167, true, (48457/250000)⟩, ⟨579, true, (100147/1000000)⟩, ⟨478, true, (49217/200000)⟩, ⟨268, true, (36723/200000)⟩, ⟨345, true, (74317/500000)⟩, ⟨135, true, (93049/125000)⟩, ⟨367, true, (118449/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨23, false, (26589525399/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 50, 51, 53, 55, 56, 57, 58, 59, 61, 62, 64, 67, 73, 76, 77, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [10, 39, 78, 43, 32, 11], ⟨36, true, (108651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 40, 79, 44, 8, 10], ⟨456, false, (135917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [12, 41, 80, 45, 12], ⟨146, false, (74287/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [25, 77, 43, 45, 30, 27], ⟨279, true, (251329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [26, 78, 44, 46, 23, 21], ⟨179, true, (129619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [13, 78, 25, 46, 16, 35], ⟨17, true, (2047/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 79, 26, 47, 13, 16], ⟨347, false, (102733/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 56, 62, 85, 43, 35], ⟨236, true, (161107/1000000)⟩⟩]
def state102 : List Endpoint := [⟨236, true, (161107/1000000)⟩, ⟨347, false, (102733/250000)⟩, ⟨17, true, (2047/8000)⟩, ⟨179, true, (129619/1000000)⟩, ⟨279, true, (251329/1000000)⟩, ⟨146, false, (74287/200000)⟩, ⟨456, false, (135917/500000)⟩, ⟨36, true, (108651/500000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 57, 63, 86, 62, 49], ⟨356, true, (229937/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [70, 11, 83, 46, 70], ⟨467, false, (63339/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [26, 81, 84, 61, 53, 67, 87], ⟨367, true, (120769/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [71, 60, 17, 84, 29, 49], ⟨457, true, (3729/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [72, 61, 18, 85, 72], ⟨167, false, (1599/6250)⟩⟩, ⟨.polynomial 35, [2, 19], ⟨135, true, (374267/500000)⟩⟩, ⟨.polynomial 36, [13, 99, 57], ⟨34, true, (271657/500000)⟩⟩, ⟨.polynomial 122, [14, 59, 92], ⟨39, true, (174217/250000)⟩⟩]
def state103 : List Endpoint := [⟨39, true, (174217/250000)⟩, ⟨34, true, (271657/500000)⟩, ⟨135, true, (374267/500000)⟩, ⟨167, false, (1599/6250)⟩, ⟨457, true, (3729/31250)⟩, ⟨367, true, (120769/1000000)⟩, ⟨467, false, (63339/250000)⟩, ⟨356, true, (229937/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 1, [100, 10, 89], ⟨15, true, (707/1600)⟩⟩, ⟨.polynomial 39, [9, 97, 8], ⟨235, true, (121011/250000)⟩⟩, ⟨.polynomial 89, [10, 23, 7], ⟨237, true, (82299/200000)⟩⟩, ⟨.polynomial 148, [100, 24, 56], ⟨247, true, (52957/125000)⟩⟩, ⟨.polynomial 149, [0, 16, 94], ⟨249, true, (153597/200000)⟩⟩, ⟨.polynomial 149, [85, 1, 95], ⟨279, false, (67399/200000)⟩⟩, ⟨.polynomial 77, [27, 74, 36], ⟨278, true, (504789/1000000)⟩⟩, ⟨.polynomial 41, [101, 12, 72], ⟨137, true, (407597/1000000)⟩⟩]
def state104 : List Endpoint := [⟨137, true, (407597/1000000)⟩, ⟨278, true, (504789/1000000)⟩, ⟨279, false, (67399/200000)⟩, ⟨249, true, (153597/200000)⟩, ⟨247, true, (52957/125000)⟩, ⟨237, true, (82299/200000)⟩, ⟨235, true, (121011/250000)⟩, ⟨15, true, (707/1600)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 43, [12, 99, 97], ⟨145, true, (19083/62500)⟩⟩, ⟨.polynomial 44, [100, 99, 20], ⟨149, true, (315619/1000000)⟩⟩, ⟨.polynomial 133, [63, 100, 28], ⟨469, true, (207483/500000)⟩⟩, ⟨.polynomial 150, [100, 33, 76], ⟨156, true, (407743/1000000)⟩⟩, ⟨.polynomial 45, [34, 78, 30], ⟨569, true, (341991/1000000)⟩⟩, ⟨.polynomial 90, [32, 79, 100], ⟨589, true, (416383/1000000)⟩⟩, ⟨.polynomial 151, [15, 12, 100, 37, 98], ⟨234, true, (122227/500000)⟩⟩, ⟨.polynomial 134, [16, 109, 42, 74, 41], ⟨36, true, (21851/100000)⟩⟩]
def state105 : List Endpoint := [⟨36, true, (21851/100000)⟩, ⟨234, true, (122227/500000)⟩, ⟨589, true, (416383/1000000)⟩, ⟨569, true, (341991/1000000)⟩, ⟨156, true, (407743/1000000)⟩, ⟨469, true, (207483/500000)⟩, ⟨149, true, (315619/1000000)⟩, ⟨145, true, (19083/62500)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨36, true, (21851/100000)⟩, ⟨234, true, (122227/500000)⟩, ⟨589, true, (416383/1000000)⟩, ⟨569, true, (341991/1000000)⟩, ⟨156, true, (407743/1000000)⟩, ⟨469, true, (207483/500000)⟩, ⟨149, true, (315619/1000000)⟩, ⟨145, true, (19083/62500)⟩, ⟨137, true, (407597/1000000)⟩, ⟨278, true, (504789/1000000)⟩, ⟨279, false, (67399/200000)⟩, ⟨249, true, (153597/200000)⟩, ⟨247, true, (52957/125000)⟩, ⟨237, true, (82299/200000)⟩, ⟨15, true, (707/1600)⟩, ⟨39, true, (174217/250000)⟩, ⟨34, true, (271657/500000)⟩, ⟨135, true, (374267/500000)⟩, ⟨167, false, (1599/6250)⟩, ⟨367, true, (120769/1000000)⟩, ⟨467, false, (63339/250000)⟩, ⟨347, false, (102733/250000)⟩, ⟨179, true, (129619/1000000)⟩, ⟨146, false, (74287/200000)⟩, ⟨456, false, (135917/500000)⟩, ⟨689, false, (347939/1000000)⟩, ⟨468, false, (32003/100000)⟩, ⟨679, true, (120929/1000000)⟩, ⟨267, true, (129619/1000000)⟩, ⟨567, true, (24183/200000)⟩, ⟨135, false, (425683/500000)⟩, ⟨134, false, (697447/1000000)⟩, ⟨13, true, (218597/500000)⟩, ⟨348, false, (210083/1000000)⟩, ⟨468, true, (117359/500000)⟩, ⟨489, true, (86417/200000)⟩, ⟨139, true, (201097/500000)⟩, ⟨349, true, (563429/1000000)⟩, ⟨349, false, (678937/1000000)⟩, ⟨134, true, (628277/1000000)⟩, ⟨124, true, (649073/1000000)⟩, ⟨245, true, (197689/500000)⟩, ⟨59, true, (44619/100000)⟩, ⟨49, true, (323981/500000)⟩, ⟨29, true, (88673/500000)⟩, ⟨24, true, (13269/40000)⟩, ⟨14, false, (62689/100000)⟩, ⟨123, true, (339807/1000000)⟩, ⟨467, true, (201037/1000000)⟩, ⟨456, true, (104689/500000)⟩, ⟨146, true, (60453/200000)⟩, ⟨379, true, (163329/1000000)⟩, ⟨67, true, (212453/1000000)⟩, ⟨56, true, (54163/200000)⟩, ⟨26, true, (5829/40000)⟩, ⟨126, true, (15863/62500)⟩, ⟨345, true, (74317/500000)⟩, ⟨138, true, (152247/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨158, false, (39858161757/50000000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 25, 27, 29, 30, 32, 33, 34, 37, 38, 40, 42, 43, 44, 45, 47, 51, 53, 54, 55, 57, 58, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 77, 78, 79, 80, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 107, [56, 57, 79, 17, 31], ⟨358, true, (164703/1000000)⟩⟩, ⟨.polynomial 48, [80, 37, 38, 58, 32], ⟨389, true, (299613/1000000)⟩⟩, ⟨.polynomial 152, [18, 37, 45, 81, 40], ⟨48, true, (434529/1000000)⟩⟩, ⟨.polynomial 50, [4, 38, 14, 82, 41], ⟨248, true, (260771/1000000)⟩⟩, ⟨.polynomial 51, [43, 39, 83, 10, 42], ⟨148, true, (443077/1000000)⟩⟩, ⟨.polynomial 135, [19, 54, 58, 12, 66], ⟨45, true, (372973/1000000)⟩⟩, ⟨.polynomial 109, [23, 82, 5, 13, 66], ⟨345, true, (15041/100000)⟩⟩, ⟨.polynomial 136, [14, 36, 56, 80, 68], ⟨457, true, (120043/1000000)⟩⟩]
def state106 : List Endpoint := [⟨457, true, (120043/1000000)⟩, ⟨345, true, (15041/100000)⟩, ⟨45, true, (372973/1000000)⟩, ⟨148, true, (443077/1000000)⟩, ⟨248, true, (260771/1000000)⟩, ⟨48, true, (434529/1000000)⟩, ⟨389, true, (299613/1000000)⟩, ⟨358, true, (164703/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 52, [40, 15, 22, 47, 38], ⟨14, true, (482879/1000000)⟩⟩, ⟨.polynomial 110, [41, 13, 23, 87, 39], ⟨16, true, (257653/1000000)⟩⟩, ⟨.polynomial 53, [42, 83, 24, 18, 40], ⟨17, true, (259307/1000000)⟩⟩, ⟨.polynomial 137, [66, 30, 39, 89, 29], ⟨236, true, (166927/1000000)⟩⟩, ⟨.polynomial 55, [93, 15, 92, 17, 36], ⟨269, true, (25897/100000)⟩⟩, ⟨.polynomial 138, [26, 87, 25, 64, 34], ⟨279, true, (261513/1000000)⟩⟩, ⟨.polynomial 80, [26, 85, 23, 88, 24], ⟨478, true, (256221/1000000)⟩⟩, ⟨.polynomial 111, [88, 42, 44, 37, 33], ⟨579, true, (105219/1000000)⟩⟩]
def state107 : List Endpoint := [⟨579, true, (105219/1000000)⟩, ⟨478, true, (256221/1000000)⟩, ⟨279, true, (261513/1000000)⟩, ⟨269, true, (25897/100000)⟩, ⟨236, true, (166927/1000000)⟩, ⟨17, true, (259307/1000000)⟩, ⟨16, true, (257653/1000000)⟩, ⟨14, true, (482879/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 153, [31, 51, 59, 14, 83], ⟨349, true, (572483/1000000)⟩⟩, ⟨.polynomial 154, [53, 91, 68, 23, 55], ⟨179, true, (131019/1000000)⟩⟩, ⟨.polynomial 139, [54, 53, 16, 24, 56], ⟨189, true, (395243/1000000)⟩⟩, ⟨.polynomial 95, [97, 61, 96, 33, 55, 72, 88], ⟨169, true, (224409/1000000)⟩⟩, ⟨.polynomial 155, [92, 14, 54, 34, 15, 73, 43], ⟨58, true, (139133/200000)⟩⟩, ⟨.polynomial 156, [28, 73, 71, 105, 70, 10, 82], ⟨47, true, (313507/1000000)⟩⟩, ⟨.polynomial 140, [53, 89, 79, 65, 101, 105, 37], ⟨148, false, (570263/1000000)⟩⟩, ⟨.polynomial 81, [40, 77, 37, 11, 55, 103, 92], ⟨126, true, (52379/200000)⟩⟩]
def state108 : List Endpoint := [⟨126, true, (52379/200000)⟩, ⟨148, false, (570263/1000000)⟩, ⟨47, true, (313507/1000000)⟩, ⟨58, true, (139133/200000)⟩, ⟨169, true, (224409/1000000)⟩, ⟨189, true, (395243/1000000)⟩, ⟨179, true, (131019/1000000)⟩, ⟨349, true, (572483/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 82, [69, 102, 105, 56, 109, 71, 55], ⟨26, true, (147841/1000000)⟩⟩, ⟨.polynomial 60, [19, 103, 74, 57, 110, 42, 56], ⟨56, true, (140397/500000)⟩⟩, ⟨.polynomial 83, [111, 34, 74, 58, 4, 104, 57], ⟨67, true, (111087/500000)⟩⟩, ⟨.polynomial 61, [112, 63, 32, 59, 70, 105, 58], ⟨69, true, (50019/125000)⟩⟩, ⟨.polynomial 126, [95, 59, 63, 60, 71, 85, 64], ⟨48, false, (539893/1000000)⟩⟩, ⟨.polynomial 126, [96, 60, 26, 65, 72, 86, 64], ⟨13, false, (535269/1000000)⟩⟩, ⟨.polynomial 126, [27, 66, 65, 62, 73, 87, 61], ⟨89, true, (804319/1000000)⟩⟩, ⟨.polynomial 126, [28, 67, 66, 63, 74, 88, 98], ⟨134, true, (648461/1000000)⟩⟩]
def state109 : List Endpoint := [⟨134, true, (648461/1000000)⟩, ⟨89, true, (804319/1000000)⟩, ⟨13, false, (535269/1000000)⟩, ⟨48, false, (539893/1000000)⟩, ⟨69, true, (50019/125000)⟩, ⟨67, true, (111087/500000)⟩, ⟨56, true, (140397/500000)⟩, ⟨26, true, (147841/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨134, true, (648461/1000000)⟩, ⟨89, true, (804319/1000000)⟩, ⟨13, false, (535269/1000000)⟩, ⟨48, false, (539893/1000000)⟩, ⟨69, true, (50019/125000)⟩, ⟨67, true, (111087/500000)⟩, ⟨56, true, (140397/500000)⟩, ⟨26, true, (147841/1000000)⟩, ⟨126, true, (52379/200000)⟩, ⟨148, false, (570263/1000000)⟩, ⟨47, true, (313507/1000000)⟩, ⟨58, true, (139133/200000)⟩, ⟨169, true, (224409/1000000)⟩, ⟨189, true, (395243/1000000)⟩, ⟨179, true, (131019/1000000)⟩, ⟨349, true, (572483/1000000)⟩, ⟨579, true, (105219/1000000)⟩, ⟨478, true, (256221/1000000)⟩, ⟨279, true, (261513/1000000)⟩, ⟨269, true, (25897/100000)⟩, ⟨17, true, (259307/1000000)⟩, ⟨16, true, (257653/1000000)⟩, ⟨14, true, (482879/1000000)⟩, ⟨457, true, (120043/1000000)⟩, ⟨345, true, (15041/100000)⟩, ⟨45, true, (372973/1000000)⟩, ⟨148, true, (443077/1000000)⟩, ⟨248, true, (260771/1000000)⟩, ⟨48, true, (434529/1000000)⟩, ⟨389, true, (299613/1000000)⟩, ⟨36, true, (21851/100000)⟩, ⟨589, true, (416383/1000000)⟩, ⟨469, true, (207483/500000)⟩, ⟨137, true, (407597/1000000)⟩, ⟨249, true, (153597/200000)⟩, ⟨247, true, (52957/125000)⟩, ⟨15, true, (707/1600)⟩, ⟨39, true, (174217/250000)⟩, ⟨34, true, (271657/500000)⟩, ⟨367, true, (120769/1000000)⟩, ⟨467, false, (63339/250000)⟩, ⟨146, false, (74287/200000)⟩, ⟨689, false, (347939/1000000)⟩, ⟨468, false, (32003/100000)⟩, ⟨267, true, (129619/1000000)⟩, ⟨134, false, (697447/1000000)⟩, ⟨13, true, (218597/500000)⟩, ⟨348, false, (210083/1000000)⟩, ⟨489, true, (86417/200000)⟩, ⟨139, true, (201097/500000)⟩, ⟨124, true, (649073/1000000)⟩, ⟨245, true, (197689/500000)⟩, ⟨59, true, (44619/100000)⟩, ⟨49, true, (323981/500000)⟩, ⟨29, true, (88673/500000)⟩, ⟨24, true, (13269/40000)⟩, ⟨14, false, (62689/100000)⟩, ⟨379, true, (163329/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨368, true, (59247/500000)⟩, ⟨17, false, (356301/1000000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨12, false, (370229004819/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 37, 40, 43, 44, 46, 47, 48, 51, 52, 55, 57, 58, 60, 63, 64, 65, 67, 68, 72, 73, 74, 75, 76, 77, 78, 83, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 126, [67, 45, 28, 49, 48, 46, 58], ⟨49, false, (787133/1000000)⟩⟩, ⟨.polynomial 97, [29, 77, 49, 31, 54, 60, 68], ⟨346, true, (3822/15625)⟩⟩, ⟨.polynomial 157, [13, 78, 33, 32, 54, 61, 69], ⟨356, true, (241077/1000000)⟩⟩, ⟨.polynomial 127, [58, 61, 25, 84, 73, 50, 69], ⟨38, true, (5549/40000)⟩⟩, ⟨.polynomial 128, [0, 78, 33, 14, 41, 21, 71], ⟨347, true, (329893/1000000)⟩⟩, ⟨.polynomial 16, [60, 78, 55, 87, 89, 28, 61], ⟨257, true, (163311/1000000)⟩⟩, ⟨.polynomial 141, [44, 79, 6, 88, 52, 29, 62], ⟨357, true, (260519/1000000)⟩⟩, ⟨.polynomial 17, [85, 19, 55, 84, 22, 79, 48], ⟨389, true, (307711/1000000)⟩⟩]
def state110 : List Endpoint := [⟨389, true, (307711/1000000)⟩, ⟨357, true, (260519/1000000)⟩, ⟨257, true, (163311/1000000)⟩, ⟨347, true, (329893/1000000)⟩, ⟨38, true, (5549/40000)⟩, ⟨356, true, (241077/1000000)⟩, ⟨346, true, (3822/15625)⟩, ⟨49, false, (787133/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 100, [63, 22, 42, 28, 62, 83, 7], ⟨127, true, (20573/62500)⟩⟩, ⟨.polynomial 158, [87, 28, 36, 85, 90, 41, 51], ⟨234, true, (62459/250000)⟩⟩, ⟨.polynomial 66, [36, 86, 68, 42, 88, 22, 55], ⟨689, true, (67543/250000)⟩⟩, ⟨.polynomial 68, [49, 25, 33, 68, 57, 85, 56], ⟨79, true, (136721/500000)⟩⟩, ⟨.polynomial 18, [12, 83, 70, 86, 90, 26, 21], ⟨379, true, (176777/1000000)⟩⟩, ⟨.polynomial 159, [58, 80, 35, 5, 59, 61, 26], ⟨34, false, (672637/1000000)⟩⟩, ⟨.polynomial 142, [36, 3, 35, 62, 97, 27, 81], ⟨146, true, (80497/250000)⟩⟩, ⟨.polynomial 19, [51, 86, 88, 16, 97, 28, 75], ⟨589, true, (10711/25000)⟩⟩]
def state111 : List Endpoint := [⟨589, true, (10711/25000)⟩, ⟨146, true, (80497/250000)⟩, ⟨34, false, (672637/1000000)⟩, ⟨379, true, (176777/1000000)⟩, ⟨79, true, (136721/500000)⟩, ⟨689, true, (67543/250000)⟩, ⟨234, true, (62459/250000)⟩, ⟨127, true, (20573/62500)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨589, true, (10711/25000)⟩, ⟨146, true, (80497/250000)⟩, ⟨34, false, (672637/1000000)⟩, ⟨379, true, (176777/1000000)⟩, ⟨79, true, (136721/500000)⟩, ⟨689, true, (67543/250000)⟩, ⟨234, true, (62459/250000)⟩, ⟨127, true, (20573/62500)⟩, ⟨389, true, (307711/1000000)⟩, ⟨357, true, (260519/1000000)⟩, ⟨257, true, (163311/1000000)⟩, ⟨347, true, (329893/1000000)⟩, ⟨356, true, (241077/1000000)⟩, ⟨346, true, (3822/15625)⟩, ⟨13, false, (535269/1000000)⟩, ⟨48, false, (539893/1000000)⟩, ⟨69, true, (50019/125000)⟩, ⟨67, true, (111087/500000)⟩, ⟨56, true, (140397/500000)⟩, ⟨26, true, (147841/1000000)⟩, ⟨126, true, (52379/200000)⟩, ⟨169, true, (224409/1000000)⟩, ⟨189, true, (395243/1000000)⟩, ⟨179, true, (131019/1000000)⟩, ⟨579, true, (105219/1000000)⟩, ⟨478, true, (256221/1000000)⟩, ⟨279, true, (261513/1000000)⟩, ⟨17, true, (259307/1000000)⟩, ⟨16, true, (257653/1000000)⟩, ⟨457, true, (120043/1000000)⟩, ⟨345, true, (15041/100000)⟩, ⟨45, true, (372973/1000000)⟩, ⟨36, true, (21851/100000)⟩, ⟨137, true, (407597/1000000)⟩, ⟨247, true, (52957/125000)⟩, ⟨367, true, (120769/1000000)⟩, ⟨467, false, (63339/250000)⟩, ⟨468, false, (32003/100000)⟩, ⟨267, true, (129619/1000000)⟩, ⟨134, false, (697447/1000000)⟩, ⟨489, true, (86417/200000)⟩, ⟨245, true, (197689/500000)⟩, ⟨138, true, (152247/500000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨469, false, (934568017381/2000000000000)⟩, ⟨289, false, (853651/1000000)⟩, ⟨125, false, (145111842489/200000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨59, false, (305052522039/500000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 32, 33, 34, 36, 37, 39, 40, 41, 46, 49, 51, 55, 56, 59, 60, 61, 64, 67, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 160, [28, 52, 17, 22, 27, 5, 49], ⟨167, true, (210191/1000000)⟩⟩, ⟨.polynomial 101, [42, 6, 61, 41, 62, 1, 46], ⟨456, true, (109441/500000)⟩⟩, ⟨.polynomial 102, [63, 54, 40, 42, 36, 7, 47], ⟨467, true, (104911/500000)⟩⟩, ⟨.polynomial 102, [64, 55, 41, 43, 37, 8, 39], ⟨289, true, (706971/1000000)⟩⟩, ⟨.polynomial 85, [23, 67, 65], ⟨24, true, (333841/1000000)⟩⟩, ⟨.polynomial 20, [37, 68, 18], ⟨34, true, (278059/500000)⟩⟩, ⟨.polynomial 113, [38, 24, 18], ⟨35, true, (740381/1000000)⟩⟩, ⟨.polynomial 161, [39, 23, 64], ⟨39, true, (355831/500000)⟩⟩]
def state112 : List Endpoint := [⟨39, true, (355831/500000)⟩, ⟨35, true, (740381/1000000)⟩, ⟨34, true, (278059/500000)⟩, ⟨24, true, (333841/1000000)⟩, ⟨289, true, (706971/1000000)⟩, ⟨467, true, (104911/500000)⟩, ⟨456, true, (109441/500000)⟩, ⟨167, true, (210191/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 162, [0, 57, 16], ⟨38, true, (154293/1000000)⟩⟩, ⟨.polynomial 21, [71, 36, 63], ⟨15, true, (445307/1000000)⟩⟩, ⟨.polynomial 72, [71, 70, 8], ⟨245, true, (202441/500000)⟩⟩, ⟨.polynomial 145, [72, 49, 8], ⟨247, true, (432441/1000000)⟩⟩, ⟨.polynomial 146, [0, 38, 67], ⟨249, true, (393477/500000)⟩⟩, ⟨.polynomial 163, [60, 9, 53], ⟨248, true, (57081/200000)⟩⟩, ⟨.polynomial 121, [27, 72, 15], ⟨134, true, (164899/250000)⟩⟩, ⟨.polynomial 121, [54, 73, 16], ⟨346, false, (282459/1000000)⟩⟩]
def state113 : List Endpoint := [⟨346, false, (282459/1000000)⟩, ⟨134, true, (164899/250000)⟩, ⟨248, true, (57081/200000)⟩, ⟨249, true, (393477/500000)⟩, ⟨247, true, (432441/1000000)⟩, ⟨245, true, (202441/500000)⟩, ⟨15, true, (445307/1000000)⟩, ⟨38, true, (154293/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 88, [0, 73, 60], ⟨349, false, (82093/125000)⟩⟩, ⟨.polynomial 22, [28, 20, 72], ⟨349, true, (59967/100000)⟩⟩, ⟨.polynomial 164, [27, 51, 72], ⟨135, true, (190279/250000)⟩⟩, ⟨.polynomial 130, [77, 54, 18], ⟨137, true, (10599/25000)⟩⟩, ⟨.polynomial 24, [78, 77, 41], ⟨139, true, (410409/1000000)⟩⟩, ⟨.polynomial 25, [50, 77, 75], ⟨145, true, (306043/1000000)⟩⟩, ⟨.polynomial 74, [78, 77, 45], ⟨149, true, (317019/1000000)⟩⟩, ⟨.polynomial 131, [60, 67, 28], ⟨489, false, (517143/1000000)⟩⟩]
def state114 : List Endpoint := [⟨489, false, (517143/1000000)⟩, ⟨149, true, (317019/1000000)⟩, ⟨145, true, (306043/1000000)⟩, ⟨139, true, (410409/1000000)⟩, ⟨137, true, (10599/25000)⟩, ⟨135, true, (190279/250000)⟩, ⟨349, true, (59967/100000)⟩, ⟨349, false, (82093/125000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 26, [49, 79, 76], ⟨489, true, (442221/1000000)⟩⟩, ⟨.polynomial 28, [0, 69], ⟨468, true, (7507/31250)⟩⟩, ⟨.polynomial 30, [16], ⟨13, true, (445307/1000000)⟩⟩, ⟨.polynomial 30, [41], ⟨15, false, (535269/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨134, false, (693957/1000000)⟩⟩, ⟨.polynomial 31, [14], ⟨145, false, (85101/250000)⟩⟩, ⟨.polynomial 32, [60], ⟨135, false, (84959/100000)⟩⟩, ⟨.polynomial 32, [12], ⟨345, false, (59721/250000)⟩⟩]
def state115 : List Endpoint := [⟨345, false, (59721/250000)⟩, ⟨135, false, (84959/100000)⟩, ⟨145, false, (85101/250000)⟩, ⟨134, false, (693957/1000000)⟩, ⟨15, false, (535269/1000000)⟩, ⟨13, true, (445307/1000000)⟩, ⟨468, true, (7507/31250)⟩, ⟨489, true, (442221/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [34, 45, 95, 64, 94, 41, 61], ⟨567, true, (62473/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [5, 87, 60, 95, 52, 93, 53], ⟨267, true, (4121/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [6, 88, 61, 96, 27, 15], ⟨357, true, (65219/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 59, 39, 97, 30, 24, 22], ⟨247, true, (1739/4000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [83, 91, 62, 0, 83], ⟨279, false, (325901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,4, false⟩, [84, 92, 63, 1, 43, 19], ⟨347, true, (332619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [85, 93, 64, 2, 24, 13], ⟨478, true, (64077/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [85, 93, 46, 49, 28, 17], ⟨457, true, (120781/1000000)⟩⟩]
def state116 : List Endpoint := [⟨457, true, (120781/1000000)⟩, ⟨478, true, (64077/250000)⟩, ⟨347, true, (332619/1000000)⟩, ⟨279, false, (325901/1000000)⟩, ⟨247, true, (1739/4000)⟩, ⟨357, true, (65219/250000)⟩, ⟨267, true, (4121/31250)⟩, ⟨567, true, (62473/500000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨457, true, (120781/1000000)⟩, ⟨478, true, (64077/250000)⟩, ⟨347, true, (332619/1000000)⟩, ⟨279, false, (325901/1000000)⟩, ⟨247, true, (1739/4000)⟩, ⟨357, true, (65219/250000)⟩, ⟨267, true, (4121/31250)⟩, ⟨567, true, (62473/500000)⟩, ⟨345, false, (59721/250000)⟩, ⟨135, false, (84959/100000)⟩, ⟨145, false, (85101/250000)⟩, ⟨134, false, (693957/1000000)⟩, ⟨13, true, (445307/1000000)⟩, ⟨468, true, (7507/31250)⟩, ⟨489, false, (517143/1000000)⟩, ⟨149, true, (317019/1000000)⟩, ⟨145, true, (306043/1000000)⟩, ⟨139, true, (410409/1000000)⟩, ⟨137, true, (10599/25000)⟩, ⟨349, false, (82093/125000)⟩, ⟨134, true, (164899/250000)⟩, ⟨245, true, (202441/500000)⟩, ⟨15, true, (445307/1000000)⟩, ⟨38, true, (154293/1000000)⟩, ⟨34, true, (278059/500000)⟩, ⟨24, true, (333841/1000000)⟩, ⟨467, true, (104911/500000)⟩, ⟨456, true, (109441/500000)⟩, ⟨167, true, (210191/1000000)⟩, ⟨146, true, (80497/250000)⟩, ⟨379, true, (176777/1000000)⟩, ⟨234, true, (62459/250000)⟩, ⟨346, true, (3822/15625)⟩, ⟨48, false, (539893/1000000)⟩, ⟨67, true, (111087/500000)⟩, ⟨45, true, (372973/1000000)⟩, ⟨138, true, (152247/500000)⟩, ⟨156, false, (187901941749/400000000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 23, 25, 29, 30, 31, 34, 35, 37, 38, 39, 41, 43, 46, 53, 55, 57, 71, 82, 83, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [11, 29, 48, 32, 24, 12], ⟨36, true, (23149/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 30, 49, 33, 12], ⟨346, false, (278969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,8, false⟩, [13, 31, 50, 34, 51, 38], ⟨368, true, (7487/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 32, 51, 35, 11, 13], ⟨456, false, (247681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [15, 33, 52, 36, 15], ⟨146, false, (356349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [16, 34, 53, 37, 22, 20], ⟨169, true, (23291/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,8, true⟩, [25, 51, 36, 8, 29, 39, 46], ⟨78, false, (316599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [26, 52, 37, 9, 38, 45], ⟨247, false, (46761/100000)⟩⟩]
def state117 : List Endpoint := [⟨247, false, (46761/100000)⟩, ⟨78, false, (316599/500000)⟩, ⟨169, true, (23291/100000)⟩, ⟨146, false, (356349/1000000)⟩, ⟨456, false, (247681/1000000)⟩, ⟨368, true, (7487/62500)⟩, ⟨346, false, (278969/1000000)⟩, ⟨36, true, (23149/100000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [27, 53, 38, 10, 25, 23], ⟨179, true, (143449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 53, 27, 14, 21, 31], ⟨17, true, (270961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 54, 56, 10, 18, 21], ⟨347, false, (380037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, false⟩, [21, 55, 57, 11, 7, 6], ⟨467, false, (45861/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [26, 54, 57, 13, 44, 9, 59], ⟨367, true, (62541/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [50, 41, 20, 57, 29, 40], ⟨457, true, (24947/200000)⟩⟩, ⟨.polynomial 36, [13, 65, 46], ⟨34, true, (284549/500000)⟩⟩, ⟨.polynomial 106, [14, 49, 2], ⟨37, true, (289373/500000)⟩⟩]
def state118 : List Endpoint := [⟨37, true, (289373/500000)⟩, ⟨34, true, (284549/500000)⟩, ⟨457, true, (24947/200000)⟩, ⟨367, true, (62541/500000)⟩, ⟨467, false, (45861/200000)⟩, ⟨347, false, (380037/1000000)⟩, ⟨17, true, (270961/1000000)⟩, ⟨179, true, (143449/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 1, [66, 6, 60], ⟨15, true, (456961/1000000)⟩⟩, ⟨.polynomial 148, [9, 23, 43], ⟨246, false, (31479/250000)⟩⟩, ⟨.polynomial 3, [20, 48, 63], ⟨349, true, (150599/250000)⟩⟩, ⟨.polynomial 41, [67, 6, 47], ⟨137, true, (428273/1000000)⟩⟩, ⟨.polynomial 42, [68, 17, 63], ⟨138, true, (4778/15625)⟩⟩, ⟨.polynomial 4, [69, 68, 15], ⟨139, true, (41891/100000)⟩⟩, ⟨.polynomial 43, [8, 68, 66], ⟨145, true, (62147/200000)⟩⟩, ⟨.polynomial 44, [69, 68, 14], ⟨149, true, (329449/1000000)⟩⟩]
def state119 : List Endpoint := [⟨149, true, (329449/1000000)⟩, ⟨145, true, (62147/200000)⟩, ⟨139, true, (41891/100000)⟩, ⟨138, true, (4778/15625)⟩, ⟨137, true, (428273/1000000)⟩, ⟨349, true, (150599/250000)⟩, ⟨246, false, (31479/250000)⟩, ⟨15, true, (456961/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨149, true, (329449/1000000)⟩, ⟨145, true, (62147/200000)⟩, ⟨139, true, (41891/100000)⟩, ⟨138, true, (4778/15625)⟩, ⟨137, true, (428273/1000000)⟩, ⟨349, true, (150599/250000)⟩, ⟨246, false, (31479/250000)⟩, ⟨15, true, (456961/1000000)⟩, ⟨37, true, (289373/500000)⟩, ⟨34, true, (284549/500000)⟩, ⟨367, true, (62541/500000)⟩, ⟨467, false, (45861/200000)⟩, ⟨347, false, (380037/1000000)⟩, ⟨78, false, (316599/500000)⟩, ⟨456, false, (247681/1000000)⟩, ⟨346, false, (278969/1000000)⟩, ⟨478, true, (64077/250000)⟩, ⟨347, true, (332619/1000000)⟩, ⟨279, false, (325901/1000000)⟩, ⟨247, true, (1739/4000)⟩, ⟨267, true, (4121/31250)⟩, ⟨345, false, (59721/250000)⟩, ⟨134, false, (693957/1000000)⟩, ⟨13, true, (445307/1000000)⟩, ⟨468, true, (7507/31250)⟩, ⟨349, false, (82093/125000)⟩, ⟨134, true, (164899/250000)⟩, ⟨245, true, (202441/500000)⟩, ⟨24, true, (333841/1000000)⟩, ⟨379, true, (176777/1000000)⟩, ⟨48, false, (539893/1000000)⟩, ⟨45, true, (372973/1000000)⟩, ⟨249, false, (853651/1000000)⟩, ⟨124, false, (385749216311/500000000000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨35, false, (170679/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 20, 22, 25, 26, 27, 28, 30, 32, 35, 36, 37, 43, 44, 45, 49, 54, 57, 59, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.polynomial 5, [16, 37, 36], ⟨489, true, (110577/250000)⟩⟩, ⟨.polynomial 165, [10, 8, 24, 32, 36], ⟨14, true, (9987/20000)⟩⟩, ⟨.polynomial 166, [11, 4, 25, 7, 24], ⟨39, true, (730091/1000000)⟩⟩, ⟨.polynomial 6, [29, 42, 8, 43, 18], ⟨139, true, (42071/100000)⟩⟩, ⟨.polynomial 167, [21, 7, 45, 8, 26], ⟨378, true, (203963/1000000)⟩⟩, ⟨.polynomial 48, [46, 1, 10, 8, 27], ⟨389, true, (160913/500000)⟩⟩, ⟨.polynomial 108, [34, 7, 4, 33, 39], ⟨45, true, (396519/1000000)⟩⟩, ⟨.polynomial 168, [35, 45, 5, 26, 40], ⟨47, true, (321633/1000000)⟩⟩]
def state120 : List Endpoint := [⟨47, true, (321633/1000000)⟩, ⟨45, true, (396519/1000000)⟩, ⟨389, true, (160913/500000)⟩, ⟨378, true, (203963/1000000)⟩, ⟨139, true, (42071/100000)⟩, ⟨39, true, (730091/1000000)⟩, ⟨14, true, (9987/20000)⟩, ⟨489, true, (110577/250000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 169, [38, 29, 1, 49, 17], ⟨458, false, (40457/250000)⟩⟩, ⟨.polynomial 170, [18, 9, 7, 14, 31], ⟨49, true, (703639/1000000)⟩⟩, ⟨.polynomial 171, [37, 34, 16, 1, 24], ⟨248, true, (155211/500000)⟩⟩, ⟨.polynomial 172, [30, 10, 0, 48, 43], ⟨478, true, (129539/500000)⟩⟩, ⟨.polynomial 173, [20, 0, 4, 7, 25], ⟨347, true, (340401/1000000)⟩⟩, ⟨.polynomial 174, [21, 50, 5, 42, 25], ⟨79, true, (72809/250000)⟩⟩, ⟨.polynomial 175, [22, 50, 0, 9, 27], ⟨379, true, (89407/500000)⟩⟩, ⟨.polynomial 176, [34, 25, 35, 2, 26], ⟨237, true, (432911/1000000)⟩⟩]
def state121 : List Endpoint := [⟨237, true, (432911/1000000)⟩, ⟨379, true, (89407/500000)⟩, ⟨79, true, (72809/250000)⟩, ⟨347, true, (340401/1000000)⟩, ⟨478, true, (129539/500000)⟩, ⟨248, true, (155211/500000)⟩, ⟨49, true, (703639/1000000)⟩, ⟨458, false, (40457/250000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨237, true, (432911/1000000)⟩, ⟨379, true, (89407/500000)⟩, ⟨49, true, (703639/1000000)⟩, ⟨389, true, (160913/500000)⟩, ⟨39, true, (730091/1000000)⟩, ⟨347, false, (380037/1000000)⟩, ⟨279, false, (325901/1000000)⟩, ⟨247, true, (1739/4000)⟩, ⟨349, false, (82093/125000)⟩, ⟨89, false, (216269855189/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 6, 10, 13, 28, 34, 35, 41, 50, 52, 53] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 138, [6, 5, 0, 11, 7], ⟨379, false, (4807/25000)⟩⟩, ⟨.polynomial 177, [5, 12, 3, 2, 9], ⟨79, true, (36871/125000)⟩⟩, ⟨.polynomial 153, [11, 10, 4, 5, 6], ⟨489, false, (234003/500000)⟩⟩, ⟨.polynomial 178, [7, 13, 1, 6, 2], ⟨89, true, (846821/1000000)⟩⟩, ⟨.polynomial 178, [13, 3, 8, 14, 7], ⟨79, false, (305877/1000000)⟩⟩, ⟨.polynomial 12, [7, 15, 1, 16, 2], ⟨79, true, (3081/10000)⟩⟩]
def state122 : List Endpoint := [⟨79, true, (3081/10000)⟩, ⟨79, false, (305877/1000000)⟩, ⟨89, true, (846821/1000000)⟩, ⟨489, false, (234003/500000)⟩, ⟨79, true, (36871/125000)⟩, ⟨379, false, (4807/25000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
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
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  exact false_of_endpoints (index := areaIndex (0,7,9))
    (l := 0) (u := 1) (low := (3081/10000)) (high := (305877/1000000))
    hstate122 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(582613/2000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨7,(749529/2000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmmpmmmpml.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmlh
