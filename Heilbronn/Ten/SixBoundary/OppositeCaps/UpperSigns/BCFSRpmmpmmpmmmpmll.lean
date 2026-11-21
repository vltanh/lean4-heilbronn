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

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmmpmll. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmll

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

def splitBox : Box := [((63131/500000),(100731/250000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((4893/10000),(795773/1000000)), ((625161/1000000),(861093/1000000)), ((298147/500000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((109631/500000),(749529/2000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((801457/1000000),1), ((63131/500000),(420973/1000000)), ((124563/1000000),(106693/250000)), ((42073/50000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((3963550899/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-80297395903/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1124856123/10000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((40812623757/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-90754804437/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-15874761171/250000000000))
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
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((14983884823/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨359, false, (73653/100000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨134, false, (412335418933/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨245, false, (3152471993/5000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨235, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨58, false, (436869/500000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨48, false, (669511/1000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨25, false, (260443577863/500000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76879627543/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (251336477701/2000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (208532998307/1000000000000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨289, true, (744487843597/2000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (199155737751/2000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (105766645953/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨69, true, (80297395903/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (446489857143/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨34, true, (176609599559/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,8) true (50527954061/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((50527954061/62500000000))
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
    cap_seed hs (4,1,9) false (56171005421/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((56171005421/125000000000))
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
    cap_seed hs (2,4,5) true (3152471993/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((3152471993/5000000000))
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
    cap_seed hs (0,5,8) false (436869/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436869/500000))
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
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,6) true (251336477701/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-251336477701/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (199155737751/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-199155737751/2000000000000))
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (3267100137/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-3267100137/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (80297395903/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-80297395903/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (625161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-625161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (176609599559/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-176609599559/500000000000))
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.2
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 77, 50], ⟨39, true, (173297/500000)⟩⟩, ⟨.polynomial 1, [73, 69, 48], ⟨245, true, (77917/250000)⟩⟩, ⟨.polynomial 2, [61, 51, 43], ⟨349, true, (98633/250000)⟩⟩, ⟨.polynomial 3, [96, 85, 94, 91, 31], ⟨13, true, (16143/100000)⟩⟩, ⟨.polynomial 4, [96, 70, 95, 74, 17], ⟨29, true, (106947/1000000)⟩⟩, ⟨.polynomial 5, [78, 73, 77, 74, 19], ⟨126, true, (145761/1000000)⟩⟩, ⟨.polynomial 6, [78, 73, 76, 74, 20], ⟨269, true, (897/6250)⟩⟩, ⟨.polynomial 7, [68, 60, 65, 64, 16], ⟨358, true, (62629/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (62629/500000)⟩, ⟨269, true, (897/6250)⟩, ⟨126, true, (145761/1000000)⟩, ⟨29, true, (106947/1000000)⟩, ⟨13, true, (16143/100000)⟩, ⟨349, true, (98633/250000)⟩, ⟨245, true, (77917/250000)⟩, ⟨39, true, (173297/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 58, 5, 63, 13], ⟨346, true, (138809/1000000)⟩⟩, ⟨.polynomial 9, [67, 61, 6, 62, 18], ⟨389, true, (8247/50000)⟩⟩, ⟨.polynomial 10, [67, 60, 66, 65, 15], ⟨356, true, (75143/500000)⟩⟩, ⟨.polynomial 11, [87, 51, 81, 69, 19], ⟨248, true, (71209/500000)⟩⟩, ⟨.polynomial 12, [85, 52, 0, 54, 24], ⟨148, true, (56373/250000)⟩⟩, ⟨.polynomial 13, [101, 52, 94, 70, 34], ⟨357, true, (95413/500000)⟩⟩, ⟨.polynomial 14, [95, 52, 94, 53, 35], ⟨578, true, (60097/500000)⟩⟩, ⟨.polynomial 15, [11, 54, 97, 69, 22], ⟨17, true, (13479/125000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (13479/125000)⟩, ⟨578, true, (60097/500000)⟩, ⟨357, true, (95413/500000)⟩, ⟨148, true, (56373/250000)⟩, ⟨248, true, (71209/500000)⟩, ⟨356, true, (75143/500000)⟩, ⟨389, true, (8247/50000)⟩, ⟨346, true, (138809/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 58, 95, 86, 38], ⟨129, true, (56957/500000)⟩⟩, ⟨.polynomial 17, [87, 47, 79, 58, 19], ⟨279, true, (39559/250000)⟩⟩, ⟨.polynomial 18, [48, 102, 58, 99, 59, 98, 37], ⟨478, true, (142243/1000000)⟩⟩, ⟨.polynomial 19, [80, 3, 67, 105, 79, 100, 26], ⟨47, true, (162243/1000000)⟩⟩, ⟨.polynomial 20, [75, 87, 70, 89, 72, 88, 36], ⟨169, true, (123877/1000000)⟩⟩, ⟨.polynomial 21, [64, 11, 53, 79, 62, 74, 24], ⟨378, true, (111123/1000000)⟩⟩, ⟨.polynomial 22, [104, 71, 61, 21, 103, 74, 28], ⟨17, true, (114221/1000000)⟩⟩, ⟨.polynomial 23, [95, 72, 88, 20, 94, 73, 38], ⟨467, true, (24197/250000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (24197/250000)⟩, ⟨17, true, (114221/1000000)⟩, ⟨378, true, (111123/1000000)⟩, ⟨169, true, (123877/1000000)⟩, ⟨47, true, (162243/1000000)⟩, ⟨478, true, (142243/1000000)⟩, ⟨279, true, (39559/250000)⟩, ⟨129, true, (56957/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 64, 3, 82, 74, 11, 29], ⟨468, true, (19411/200000)⟩⟩, ⟨.polynomial 25, [113, 67, 107, 22, 21, 69, 32], ⟨49, true, (173911/500000)⟩⟩, ⟨.polynomial 26, [4, 63, 56, 83, 16, 65, 27], ⟨379, true, (111591/1000000)⟩⟩, ⟨.polynomial 27, [119, 62, 1, 95, 22, 74, 39], ⟨56, true, (70609/500000)⟩⟩, ⟨.polynomial 28, [120, 62, 98, 109, 23, 74, 50], ⟨257, true, (60611/500000)⟩⟩, ⟨.polynomial 29, [102, 60, 71, 94, 12, 5, 41], ⟨167, true, (25567/250000)⟩⟩, ⟨.polynomial 30, [91, 0, 78, 81, 90, 66, 37], ⟨467, true, (2527/25000)⟩⟩, ⟨.polynomial 31, [69, 81, 84, 66, 23, 10, 38], ⟨689, true, (149933/1000000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (149933/1000000)⟩, ⟨467, true, (2527/25000)⟩, ⟨167, true, (25567/250000)⟩, ⟨257, true, (60611/500000)⟩, ⟨56, true, (70609/500000)⟩, ⟨379, true, (111591/1000000)⟩, ⟨49, true, (173911/500000)⟩, ⟨468, true, (19411/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [120, 64, 114, 5, 28, 66, 39], ⟨79, true, (121109/1000000)⟩⟩, ⟨.polynomial 33, [90, 63, 86, 67, 25, 65, 34], ⟨379, true, (63169/500000)⟩⟩, ⟨.polynomial 34, [117, 112, 9], ⟨48, true, (56611/200000)⟩⟩, ⟨.polynomial 35, [15, 2, 76], ⟨49, true, (11761/31250)⟩⟩, ⟨.polynomial 36, [117, 13, 75], ⟨15, true, (300221/1000000)⟩⟩, ⟨.polynomial 37, [118, 4, 71], ⟨59, true, (307109/1000000)⟩⟩, ⟨.polynomial 38, [113, 106, 27], ⟨235, true, (168143/500000)⟩⟩, ⟨.polynomial 39, [10, 21, 73], ⟨259, true, (186229/500000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (186229/500000)⟩, ⟨235, true, (168143/500000)⟩, ⟨59, true, (307109/1000000)⟩, ⟨15, true, (300221/1000000)⟩, ⟨49, true, (11761/31250)⟩, ⟨48, true, (56611/200000)⟩, ⟨379, true, (63169/500000)⟩, ⟨79, true, (121109/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨259, true, (186229/500000)⟩, ⟨235, true, (168143/500000)⟩, ⟨59, true, (307109/1000000)⟩, ⟨15, true, (300221/1000000)⟩, ⟨49, true, (11761/31250)⟩, ⟨48, true, (56611/200000)⟩, ⟨379, true, (63169/500000)⟩, ⟨79, true, (121109/1000000)⟩, ⟨689, true, (149933/1000000)⟩, ⟨467, true, (2527/25000)⟩, ⟨56, true, (70609/500000)⟩, ⟨17, true, (114221/1000000)⟩, ⟨169, true, (123877/1000000)⟩, ⟨478, true, (142243/1000000)⟩, ⟨279, true, (39559/250000)⟩, ⟨578, true, (60097/500000)⟩, ⟨357, true, (95413/500000)⟩, ⟨148, true, (56373/250000)⟩, ⟨356, true, (75143/500000)⟩, ⟨346, true, (138809/1000000)⟩, ⟨358, true, (62629/500000)⟩, ⟨269, true, (897/6250)⟩, ⟨126, true, (145761/1000000)⟩, ⟨29, true, (106947/1000000)⟩, ⟨245, true, (77917/250000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨359, false, (73653/100000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨245, false, (3152471993/5000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨235, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨58, false, (436869/500000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨48, false, (669511/1000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨69, true, (80297395903/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (446489857143/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨34, true, (176609599559/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 17, 19, 21, 22, 25, 26, 27, 29, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 79, 81, 82, 83, 84, 85, 86, 88, 90, 93, 95, 97, 98, 100, 101, 103, 104, 108, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [32, 18, 68], ⟨156, false, (617807/1000000)⟩⟩, ⟨.polynomial 41, [17, 7, 58], ⟨359, true, (102541/250000)⟩⟩, ⟨.polynomial 42, [70, 68, 14], ⟨139, true, (309877/1000000)⟩⟩, ⟨.polynomial 43, [12, 62, 57], ⟨469, true, (7177/25000)⟩⟩, ⟨.polynomial 44, [17, 63, 57], ⟨489, true, (328243/1000000)⟩⟩, ⟨.polynomial 45, [20, 62, 58], ⟨589, true, (153097/500000)⟩⟩, ⟨.polynomial 46, [9, 5], ⟨16, true, (1858/15625)⟩⟩, ⟨.polynomial 47, [3, 35], ⟨146, true, (6439/40000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (6439/40000)⟩, ⟨16, true, (1858/15625)⟩, ⟨589, true, (153097/500000)⟩, ⟨489, true, (328243/1000000)⟩, ⟨469, true, (7177/25000)⟩, ⟨139, true, (309877/1000000)⟩, ⟨359, true, (102541/250000)⟩, ⟨156, false, (617807/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [11], ⟨13, true, (300221/1000000)⟩⟩, ⟨.polynomial 49, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 50, [79], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [61, 30, 97, 100, 14, 80, 76], ⟨156, true, (83761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 31, 98, 101, 97, 28, 76], ⟨567, true, (52637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [63, 32, 99, 102, 96, 10, 73], ⟨169, true, (143549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [62, 80, 95, 103, 98, 34, 8], ⟨568, true, (91591/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [60, 73, 26, 100, 107, 90, 37], ⟨267, true, (12579/125000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (12579/125000)⟩, ⟨568, true, (91591/500000)⟩, ⟨169, true, (143549/1000000)⟩, ⟨567, true, (52637/500000)⟩, ⟨156, true, (83761/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300221/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 74, 27, 101, 107, 88, 87], ⟨347, true, (44549/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [62, 75, 28, 102, 105, 37, 84], ⟨378, true, (125637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 3, 100, 28, 113, 19, 97], ⟨236, true, (23779/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [62, 76, 26, 104, 24, 82, 14], ⟨478, true, (154461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [62, 76, 102, 13, 107, 85, 83], ⟨456, true, (136821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 39, 96, 2, 114, 12, 24], ⟨16, true, (19077/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [61, 88, 43, 3, 95, 4, 75], ⟨678, true, (24569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 2, 98, 100, 46, 27, 25], ⟨69, true, (176209/1000000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (176209/1000000)⟩, ⟨678, true, (24569/200000)⟩, ⟨16, true, (19077/125000)⟩, ⟨456, true, (136821/1000000)⟩, ⟨478, true, (154461/1000000)⟩, ⟨236, true, (23779/200000)⟩, ⟨378, true, (125637/1000000)⟩, ⟨347, true, (44549/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 3, 99, 101, 100, 24], ⟨269, true, (78653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 17, 47, 102, 104, 95, 92], ⟨368, true, (113037/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [61, 82, 100, 48, 50, 91, 89], ⟨456, true, (139087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [62, 83, 101, 49, 103, 87, 22], ⟨469, true, (167527/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [63, 84, 102, 50, 42, 83, 81], ⟨679, true, (100429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 21, 97, 48, 124, 123, 122], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 87, 36, 46, 21, 33, 113], ⟨17, true, (15471/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 17, 97, 99, 100, 29], ⟨356, true, (34109/200000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (34109/200000)⟩, ⟨17, true, (15471/100000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (100429/1000000)⟩, ⟨469, true, (167527/500000)⟩, ⟨456, true, (139087/1000000)⟩, ⟨368, true, (113037/1000000)⟩, ⟨269, true, (78653/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (34109/200000)⟩, ⟨17, true, (15471/100000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (100429/1000000)⟩, ⟨469, true, (167527/500000)⟩, ⟨456, true, (139087/1000000)⟩, ⟨368, true, (113037/1000000)⟩, ⟨269, true, (78653/500000)⟩, ⟨69, true, (176209/1000000)⟩, ⟨678, true, (24569/200000)⟩, ⟨16, true, (19077/125000)⟩, ⟨478, true, (154461/1000000)⟩, ⟨236, true, (23779/200000)⟩, ⟨347, true, (44549/200000)⟩, ⟨267, true, (12579/125000)⟩, ⟨169, true, (143549/1000000)⟩, ⟨567, true, (52637/500000)⟩, ⟨156, true, (83761/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300221/1000000)⟩, ⟨489, true, (328243/1000000)⟩, ⟨139, true, (309877/1000000)⟩, ⟨359, true, (102541/250000)⟩, ⟨379, true, (63169/500000)⟩, ⟨689, true, (149933/1000000)⟩, ⟨578, true, (60097/500000)⟩, ⟨148, true, (56373/250000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨58, false, (436869/500000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨48, false, (669511/1000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (3267100137/20000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (258796476043/1000000000000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨34, true, (176609599559/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 27, 29, 30, 38, 40, 47, 49, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 117, 118, 119, 122, 123, 125, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [33, 15, 65, 67, 69, 27, 21], ⟨468, true, (149799/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 58, 61, 64, 86, 85, 21], ⟨37, true, (371107/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [33, 56, 60, 62, 84, 12, 10], ⟨67, true, (61279/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [34, 57, 61, 63, 22, 36], ⟨137, false, (547179/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [34, 57, 62, 15, 51, 45], ⟨78, false, (713763/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 58, 61, 31, 73, 71, 27], ⟨137, true, (68513/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [34, 59, 62, 32, 6, 12, 71], ⟨367, true, (21327/200000)⟩⟩, ⟨.polynomial 51, [81, 59], ⟨49, true, (415773/1000000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (415773/1000000)⟩, ⟨367, true, (21327/200000)⟩, ⟨137, true, (68513/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨67, true, (61279/500000)⟩, ⟨37, true, (371107/1000000)⟩, ⟨468, true, (149799/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [22, 11], ⟨249, true, (707911/1000000)⟩⟩, ⟨.polynomial 53, [2, 25], ⟨135, true, (718759/1000000)⟩⟩, ⟨.polynomial 54, [12, 92, 85], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 55, [93, 90, 10], ⟨48, true, (335799/1000000)⟩⟩, ⟨.polynomial 56, [93, 13, 69], ⟨15, true, (34071/100000)⟩⟩, ⟨.polynomial 57, [10, 92, 22], ⟨78, true, (338403/1000000)⟩⟩, ⟨.polynomial 58, [26, 87, 14], ⟨235, true, (9561/25000)⟩⟩, ⟨.polynomial 1, [90, 88, 20], ⟨245, true, (325087/1000000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (325087/1000000)⟩, ⟨235, true, (9561/25000)⟩, ⟨78, true, (338403/1000000)⟩, ⟨15, true, (34071/100000)⟩, ⟨48, true, (335799/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718759/1000000)⟩, ⟨249, true, (707911/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [88, 23, 41], ⟨289, true, (400239/1000000)⟩⟩, ⟨.polynomial 2, [30, 41, 75], ⟨349, true, (442083/1000000)⟩⟩, ⟨.polynomial 60, [85, 24, 73], ⟨138, true, (299037/1000000)⟩⟩, ⟨.polynomial 61, [86, 84, 34], ⟨139, true, (329549/1000000)⟩⟩, ⟨.polynomial 62, [31, 78, 73], ⟨489, true, (340461/1000000)⟩⟩, ⟨.polynomial 63, [108, 11, 41, 6, 70], ⟨123, true, (42193/200000)⟩⟩, ⟨.polynomial 64, [106, 89, 42, 22, 56], ⟨36, true, (126979/1000000)⟩⟩, ⟨.polynomial 7, [94, 4, 92, 13, 42], ⟨358, true, (150323/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (150323/1000000)⟩, ⟨36, true, (126979/1000000)⟩, ⟨123, true, (42193/200000)⟩, ⟨489, true, (340461/1000000)⟩, ⟨139, true, (329549/1000000)⟩, ⟨138, true, (299037/1000000)⟩, ⟨349, true, (442083/1000000)⟩, ⟨289, true, (400239/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [93, 4, 6, 5, 43], ⟨389, true, (225863/1000000)⟩⟩, ⟨.polynomial 10, [15, 90, 48, 92, 58], ⟨356, true, (174369/1000000)⟩⟩, ⟨.polynomial 11, [104, 5, 17, 95, 61], ⟨248, true, (39269/250000)⟩⟩, ⟨.polynomial 12, [103, 6, 0, 86, 65], ⟨148, true, (269839/1000000)⟩⟩, ⟨.polynomial 13, [112, 85, 109, 18, 73], ⟨357, true, (24301/125000)⟩⟩, ⟨.polynomial 65, [49, 46, 16, 96, 63], ⟨16, true, (15361/100000)⟩⟩, ⟨.polynomial 15, [50, 87, 17, 24, 64], ⟨17, true, (167967/1000000)⟩⟩, ⟨.polynomial 17, [22, 84, 14, 89, 61], ⟨279, true, (32891/200000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (32891/200000)⟩, ⟨17, true, (167967/1000000)⟩, ⟨16, true, (15361/100000)⟩, ⟨357, true, (24301/125000)⟩, ⟨148, true, (269839/1000000)⟩, ⟨248, true, (39269/250000)⟩, ⟨356, true, (174369/1000000)⟩, ⟨389, true, (225863/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [103, 1, 96, 30, 102, 113, 66], ⟨47, true, (201787/1000000)⟩⟩, ⟨.polynomial 66, [23, 35, 20, 45, 53, 106, 82], ⟨126, true, (1107/6250)⟩⟩, ⟨.polynomial 67, [96, 46, 10, 109, 103, 107, 52], ⟨268, true, (22017/200000)⟩⟩, ⟨.polynomial 68, [118, 102, 40, 55, 117, 25, 54], ⟨56, true, (184007/1000000)⟩⟩, ⟨.polynomial 69, [119, 17, 98, 56, 24, 26, 55], ⟨58, true, (30051/62500)⟩⟩, ⟨.polynomial 70, [119, 17, 41, 57, 29, 104, 56], ⟨69, true, (58913/250000)⟩⟩, ⟨.polynomial 71, [11, 18, 17, 16, 29, 19, 57], ⟨289, true, (232511/500000)⟩⟩, ⟨.polynomial 72, [12, 104, 18, 51, 30, 45, 75], ⟨346, true, (154331/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (154331/1000000)⟩, ⟨289, true, (232511/500000)⟩, ⟨69, true, (58913/250000)⟩, ⟨58, true, (30051/62500)⟩, ⟨56, true, (184007/1000000)⟩, ⟨268, true, (22017/200000)⟩, ⟨126, true, (1107/6250)⟩, ⟨47, true, (201787/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (154331/1000000)⟩, ⟨289, true, (232511/500000)⟩, ⟨69, true, (58913/250000)⟩, ⟨58, true, (30051/62500)⟩, ⟨56, true, (184007/1000000)⟩, ⟨268, true, (22017/200000)⟩, ⟨126, true, (1107/6250)⟩, ⟨47, true, (201787/1000000)⟩, ⟨279, true, (32891/200000)⟩, ⟨17, true, (167967/1000000)⟩, ⟨16, true, (15361/100000)⟩, ⟨357, true, (24301/125000)⟩, ⟨148, true, (269839/1000000)⟩, ⟨356, true, (174369/1000000)⟩, ⟨389, true, (225863/1000000)⟩, ⟨358, true, (150323/1000000)⟩, ⟨36, true, (126979/1000000)⟩, ⟨489, true, (340461/1000000)⟩, ⟨139, true, (329549/1000000)⟩, ⟨138, true, (299037/1000000)⟩, ⟨349, true, (442083/1000000)⟩, ⟨245, true, (325087/1000000)⟩, ⟨78, true, (338403/1000000)⟩, ⟨15, true, (34071/100000)⟩, ⟨48, true, (335799/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718759/1000000)⟩, ⟨249, true, (707911/1000000)⟩, ⟨137, true, (68513/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨468, true, (149799/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (167527/500000)⟩, ⟨368, true, (113037/1000000)⟩, ⟨236, true, (23779/200000)⟩, ⟨169, true, (143549/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300221/1000000)⟩, ⟨359, true, (102541/250000)⟩, ⟨379, true, (63169/500000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨349, false, (386600686127/500000000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨58, false, (436869/500000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 39, 42, 44, 46, 52, 55, 59, 60, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 113, 115, 116, 117, 119, 120, 121, 122, 124, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [21, 77, 82, 20, 83, 39, 53], ⟨456, true, (148659/1000000)⟩⟩, ⟨.polynomial 74, [27, 90, 24, 1, 39, 0, 62], ⟨146, true, (95261/500000)⟩⟩, ⟨.polynomial 75, [90, 19, 24, 75, 5, 72, 61], ⟨578, true, (32543/250000)⟩⟩, ⟨.polynomial 76, [82, 69, 20, 31, 17, 75, 51], ⟨178, true, (23649/125000)⟩⟩, ⟨.polynomial 77, [85, 71, 80, 38, 30, 35, 41], ⟨568, true, (210991/1000000)⟩⟩, ⟨.polynomial 78, [17, 82, 24, 38, 84, 41, 42], ⟨689, true, (96143/500000)⟩⟩, ⟨.polynomial 32, [96, 72, 29, 46, 44, 74, 53], ⟨79, true, (149931/1000000)⟩⟩, ⟨.polynomial 33, [33, 72, 26, 75, 22, 73, 49], ⟨379, true, (67187/500000)⟩⟩]
def state14 : List Endpoint := [⟨379, true, (67187/500000)⟩, ⟨79, true, (149931/1000000)⟩, ⟨689, true, (96143/500000)⟩, ⟨568, true, (210991/1000000)⟩, ⟨178, true, (23649/125000)⟩, ⟨578, true, (32543/250000)⟩, ⟨146, true, (95261/500000)⟩, ⟨456, true, (148659/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [24, 97, 8], ⟨34, true, (37431/100000)⟩⟩, ⟨.polynomial 35, [16, 2, 79], ⟨49, true, (222359/500000)⟩⟩, ⟨.polynomial 36, [98, 19, 79], ⟨15, true, (353967/1000000)⟩⟩, ⟨.polynomial 80, [15, 97, 6], ⟨58, true, (243999/500000)⟩⟩, ⟨.polynomial 81, [22, 98, 79], ⟨18, true, (33961/100000)⟩⟩, ⟨.polynomial 82, [99, 15, 7], ⟨89, true, (260469/500000)⟩⟩, ⟨.polynomial 38, [49, 96, 27], ⟨235, true, (48283/125000)⟩⟩, ⟨.polynomial 83, [98, 97, 14], ⟨245, true, (334659/1000000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (334659/1000000)⟩, ⟨235, true, (48283/125000)⟩, ⟨89, true, (260469/500000)⟩, ⟨18, true, (33961/100000)⟩, ⟨58, true, (243999/500000)⟩, ⟨15, true, (353967/1000000)⟩, ⟨49, true, (222359/500000)⟩, ⟨34, true, (37431/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [27, 8, 84], ⟨359, true, (210891/500000)⟩⟩, ⟨.polynomial 84, [86, 14, 13], ⟨158, true, (103091/250000)⟩⟩, ⟨.polynomial 45, [15, 86, 83], ⟨589, true, (79043/250000)⟩⟩, ⟨.polynomial 85, [43, 83], ⟨248, true, (82987/500000)⟩⟩, ⟨.polynomial 48, [9], ⟨13, true, (353967/1000000)⟩⟩, ⟨.polynomial 50, [47], ⟨345, false, (281241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 22, 111, 38, 11, 48, 98], ⟨156, true, (174893/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 23, 112, 39, 111, 34, 98], ⟨567, true, (105723/1000000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (105723/1000000)⟩, ⟨156, true, (174893/500000)⟩, ⟨345, false, (281241/1000000)⟩, ⟨13, true, (353967/1000000)⟩, ⟨248, true, (82987/500000)⟩, ⟨589, true, (79043/250000)⟩, ⟨158, true, (103091/250000)⟩, ⟨359, true, (210891/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [86, 24, 113, 40, 111, 42, 95], ⟨169, true, (9659/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 102, 27, 41, 49, 104, 42], ⟨468, true, (159979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [86, 103, 28, 42, 14, 41, 7], ⟨568, true, (215393/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 96, 36, 115, 59, 109, 33], ⟨267, true, (108639/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 97, 37, 116, 19, 109, 108], ⟨347, true, (56449/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [87, 98, 38, 117, 17, 11], ⟨578, true, (32561/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [87, 3, 116, 34, 122, 15, 115], ⟨236, true, (62107/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [87, 99, 24, 119, 56, 15, 58], ⟨247, true, (73777/200000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (73777/200000)⟩, ⟨236, true, (62107/500000)⟩, ⟨578, true, (32561/250000)⟩, ⟨347, true, (56449/250000)⟩, ⟨267, true, (108639/1000000)⟩, ⟨568, true, (215393/1000000)⟩, ⟨468, true, (159979/1000000)⟩, ⟨169, true, (9659/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, true, (73777/200000)⟩, ⟨236, true, (62107/500000)⟩, ⟨578, true, (32561/250000)⟩, ⟨347, true, (56449/250000)⟩, ⟨267, true, (108639/1000000)⟩, ⟨468, true, (159979/1000000)⟩, ⟨169, true, (9659/62500)⟩, ⟨567, true, (105723/1000000)⟩, ⟨156, true, (174893/500000)⟩, ⟨345, false, (281241/1000000)⟩, ⟨13, true, (353967/1000000)⟩, ⟨248, true, (82987/500000)⟩, ⟨359, true, (210891/500000)⟩, ⟨245, true, (334659/1000000)⟩, ⟨89, true, (260469/500000)⟩, ⟨18, true, (33961/100000)⟩, ⟨15, true, (353967/1000000)⟩, ⟨49, true, (222359/500000)⟩, ⟨34, true, (37431/100000)⟩, ⟨379, true, (67187/500000)⟩, ⟨79, true, (149931/1000000)⟩, ⟨146, true, (95261/500000)⟩, ⟨456, true, (148659/1000000)⟩, ⟨346, true, (154331/1000000)⟩, ⟨289, true, (232511/500000)⟩, ⟨268, true, (22017/200000)⟩, ⟨126, true, (1107/6250)⟩, ⟨279, true, (32891/200000)⟩, ⟨357, true, (24301/125000)⟩, ⟨389, true, (225863/1000000)⟩, ⟨489, true, (340461/1000000)⟩, ⟨139, true, (329549/1000000)⟩, ⟨138, true, (299037/1000000)⟩, ⟨48, true, (335799/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718759/1000000)⟩, ⟨249, true, (707911/1000000)⟩, ⟨137, true, (68513/200000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨469, true, (167527/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24, 25, 30, 31, 32, 33, 37, 38, 40, 43, 46, 49, 50, 51, 56, 57, 58, 59, 60, 61, 62, 65, 69, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 67, 20, 87, 88, 22, 40], ⟨467, true, (140947/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [57, 68, 21, 88, 34, 74, 31], ⟨478, true, (163849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 23, 28, 84, 86, 80, 34], ⟨368, true, (28799/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [53, 69, 28, 29, 39, 73, 33], ⟨469, true, (341179/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [54, 70, 29, 30, 31, 69, 68], ⟨679, true, (50569/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 26, 82, 28, 96, 39, 95], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [54, 74, 43, 34, 16, 22], ⟨17, true, (89523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [55, 75, 44, 35, 16, 48], ⟨347, false, (468183/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (468183/1000000)⟩, ⟨17, true, (89523/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (50569/500000)⟩, ⟨469, true, (341179/1000000)⟩, ⟨368, true, (28799/250000)⟩, ⟨478, true, (163849/1000000)⟩, ⟨467, true, (140947/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [55, 14, 84, 85, 43, 20], ⟨356, true, (44041/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 77, 80, 83, 27, 98, 19], ⟨37, true, (51081/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 75, 79, 81, 43, 25, 24], ⟨78, true, (374903/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [56, 76, 80, 82, 89, 43, 40], ⟨378, true, (163137/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [54, 76, 79, 14, 47, 44, 43], ⟨137, true, (45457/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 77, 80, 15, 4, 10, 89], ⟨367, true, (53861/500000)⟩⟩, ⟨.polynomial 52, [18, 9], ⟨249, true, (716627/1000000)⟩⟩, ⟨.polynomial 53, [1, 22], ⟨135, true, (144059/200000)⟩⟩]
def state19 : List Endpoint := [⟨135, true, (144059/200000)⟩, ⟨249, true, (716627/1000000)⟩, ⟨367, true, (53861/500000)⟩, ⟨137, true, (45457/125000)⟩, ⟨378, true, (163137/1000000)⟩, ⟨78, true, (374903/1000000)⟩, ⟨37, true, (51081/125000)⟩, ⟨356, true, (44041/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [10, 104, 98], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 55, [105, 102, 22], ⟨48, true, (345979/1000000)⟩⟩, ⟨.polynomial 56, [105, 11, 86], ⟨15, true, (182523/500000)⟩⟩, ⟨.polynomial 86, [20, 23, 5], ⟨237, true, (13623/40000)⟩⟩, ⟨.polynomial 2, [23, 39, 89], ⟨349, true, (45317/100000)⟩⟩, ⟨.polynomial 60, [98, 18, 87], ⟨138, true, (75299/250000)⟩⟩, ⟨.polynomial 61, [99, 98, 28], ⟨139, true, (5321/15625)⟩⟩, ⟨.polynomial 62, [21, 92, 87], ⟨489, true, (349849/1000000)⟩⟩]
def state20 : List Endpoint := [⟨489, true, (349849/1000000)⟩, ⟨139, true, (5321/15625)⟩, ⟨138, true, (75299/250000)⟩, ⟨349, true, (45317/100000)⟩, ⟨237, true, (13623/40000)⟩, ⟨15, true, (182523/500000)⟩, ⟨48, true, (345979/1000000)⟩, ⟨24, true, (153043/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨489, true, (349849/1000000)⟩, ⟨139, true, (5321/15625)⟩, ⟨138, true, (75299/250000)⟩, ⟨349, true, (45317/100000)⟩, ⟨237, true, (13623/40000)⟩, ⟨15, true, (182523/500000)⟩, ⟨48, true, (345979/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (144059/200000)⟩, ⟨249, true, (716627/1000000)⟩, ⟨137, true, (45457/125000)⟩, ⟨378, true, (163137/1000000)⟩, ⟨78, true, (374903/1000000)⟩, ⟨37, true, (51081/125000)⟩, ⟨356, true, (44041/250000)⟩, ⟨347, false, (468183/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (341179/1000000)⟩, ⟨368, true, (28799/250000)⟩, ⟨467, true, (140947/1000000)⟩, ⟨247, true, (73777/200000)⟩, ⟨236, true, (62107/500000)⟩, ⟨169, true, (9659/62500)⟩, ⟨156, true, (174893/500000)⟩, ⟨345, false, (281241/1000000)⟩, ⟨13, true, (353967/1000000)⟩, ⟨248, true, (82987/500000)⟩, ⟨359, true, (210891/500000)⟩, ⟨245, true, (334659/1000000)⟩, ⟨49, true, (222359/500000)⟩, ⟨379, true, (67187/500000)⟩, ⟨289, true, (232511/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 30, 32, 33, 34, 35, 36, 37, 41, 43, 48, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 64, [81, 69, 25, 14, 41], ⟨36, true, (69967/500000)⟩⟩, ⟨.polynomial 7, [73, 3, 71, 9, 35], ⟨358, true, (150937/1000000)⟩⟩, ⟨.polynomial 9, [72, 3, 5, 4, 36], ⟨389, true, (58309/250000)⟩⟩, ⟨.polynomial 12, [78, 3, 29, 65, 47], ⟨148, true, (55747/200000)⟩⟩, ⟨.polynomial 87, [24, 4, 30, 65, 48], ⟨478, true, (20631/125000)⟩⟩, ⟨.polynomial 88, [86, 72, 10, 77, 46], ⟨45, true, (261443/1000000)⟩⟩, ⟨.polynomial 13, [87, 66, 85, 14, 56], ⟨357, true, (19463/100000)⟩⟩, ⟨.polynomial 65, [32, 30, 12, 76, 48], ⟨16, true, (183211/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (183211/1000000)⟩, ⟨357, true, (19463/100000)⟩, ⟨45, true, (261443/1000000)⟩, ⟨478, true, (20631/125000)⟩, ⟨148, true, (55747/200000)⟩, ⟨389, true, (58309/250000)⟩, ⟨358, true, (150937/1000000)⟩, ⟨36, true, (69967/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [33, 68, 13, 18, 49], ⟨17, true, (38479/200000)⟩⟩, ⟨.polynomial 89, [19, 70, 39, 72, 24], ⟨179, true, (6183/62500)⟩⟩, ⟨.polynomial 17, [19, 67, 41, 71, 47], ⟨279, true, (87681/500000)⟩⟩, ⟨.polynomial 19, [83, 2, 78, 24, 82, 90, 52], ⟨47, true, (217891/1000000)⟩⟩, ⟨.polynomial 66, [20, 28, 17, 33, 37, 85, 65], ⟨126, true, (95669/500000)⟩⟩, ⟨.polynomial 67, [78, 34, 11, 87, 83, 86, 37], ⟨268, true, (121739/1000000)⟩⟩, ⟨.polynomial 69, [8, 16, 79, 39, 20, 22, 48], ⟨58, true, (100103/200000)⟩⟩, ⟨.polynomial 90, [95, 25, 34, 40, 3, 84, 49], ⟨67, true, (9013/62500)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (9013/62500)⟩, ⟨58, true, (100103/200000)⟩, ⟨268, true, (121739/1000000)⟩, ⟨126, true, (95669/500000)⟩, ⟨47, true, (217891/1000000)⟩, ⟨279, true, (87681/500000)⟩, ⟨179, true, (6183/62500)⟩, ⟨17, true, (38479/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [96, 17, 33, 41, 45, 85, 50], ⟨69, true, (268787/1000000)⟩⟩, ⟨.polynomial 72, [43, 85, 17, 38, 26, 35, 59], ⟨346, true, (161569/1000000)⟩⟩, ⟨.polynomial 73, [46, 86, 91, 21, 92, 45, 64], ⟨456, true, (76367/500000)⟩⟩, ⟨.polynomial 74, [27, 99, 24, 1, 44, 0, 72], ⟨146, true, (209071/1000000)⟩⟩, ⟨.polynomial 75, [99, 20, 32, 84, 5, 81, 71], ⟨578, true, (68767/500000)⟩⟩, ⟨.polynomial 78, [17, 89, 23, 38, 91, 43, 55], ⟨689, true, (99207/500000)⟩⟩, ⟨.polynomial 32, [103, 12, 27, 52, 47, 81, 63], ⟨79, true, (167017/1000000)⟩⟩, ⟨.polynomial 33, [31, 80, 25, 82, 21, 13, 59], ⟨379, true, (135977/1000000)⟩⟩]
def state23 : List Endpoint := [⟨379, true, (135977/1000000)⟩, ⟨79, true, (167017/1000000)⟩, ⟨689, true, (99207/500000)⟩, ⟨578, true, (68767/500000)⟩, ⟨146, true, (209071/1000000)⟩, ⟨456, true, (76367/500000)⟩, ⟨346, true, (161569/1000000)⟩, ⟨69, true, (268787/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 79, [23, 104, 6], ⟨34, true, (394503/1000000)⟩⟩, ⟨.polynomial 35, [13, 2, 86], ⟨49, true, (119477/250000)⟩⟩, ⟨.polynomial 36, [105, 17, 86], ⟨15, true, (75679/200000)⟩⟩, ⟨.polynomial 81, [19, 104, 85], ⟨18, true, (369211/1000000)⟩⟩, ⟨.polynomial 82, [105, 11, 6], ⟨89, true, (560201/1000000)⟩⟩, ⟨.polynomial 83, [103, 102, 10], ⟨245, true, (169367/500000)⟩⟩, ⟨.polynomial 41, [23, 6, 89], ⟨359, true, (423607/1000000)⟩⟩, ⟨.polynomial 91, [94, 92, 21], ⟨149, true, (4452/15625)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (4452/15625)⟩, ⟨359, true, (423607/1000000)⟩, ⟨245, true, (169367/500000)⟩, ⟨89, true, (560201/1000000)⟩, ⟨18, true, (369211/1000000)⟩, ⟨15, true, (75679/200000)⟩, ⟨49, true, (119477/250000)⟩, ⟨34, true, (394503/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [27, 93, 89], ⟨489, true, (43881/125000)⟩⟩, ⟨.polynomial 85, [39, 89], ⟨248, true, (85503/500000)⟩⟩, ⟨.polynomial 48, [7], ⟨13, true, (75679/200000)⟩⟩, ⟨.polynomial 50, [43], ⟨345, false, (55941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [90, 18, 116, 35, 9, 44, 103], ⟨156, true, (89009/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [91, 19, 117, 36, 116, 30, 103], ⟨567, true, (105751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [92, 20, 118, 37, 116, 39, 6], ⟨169, true, (80147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [91, 107, 22, 38, 45, 109, 6], ⟨468, true, (166967/1000000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (166967/1000000)⟩, ⟨169, true, (80147/500000)⟩, ⟨567, true, (105751/1000000)⟩, ⟨156, true, (89009/250000)⟩, ⟨345, false, (55941/200000)⟩, ⟨13, true, (75679/200000)⟩, ⟨248, true, (85503/500000)⟩, ⟨489, true, (43881/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [92, 108, 23, 39, 52, 51, 97], ⟨678, true, (148899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 101, 32, 120, 57, 114, 28], ⟨267, true, (111143/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [92, 102, 33, 121, 17, 114, 113], ⟨347, true, (228717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [92, 102, 20, 122, 50, 13, 52], ⟨247, true, (5842/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [93, 103, 21, 123, 124, 25, 61], ⟨467, true, (9023/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [77, 4, 122, 29, 128, 49, 121], ⟨236, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 26, 33, 120, 122, 116, 48], ⟨368, true, (115429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [91, 108, 36, 3, 91], ⟨279, false, (408549/1000000)⟩⟩]
def state26 : List Endpoint := [⟨279, false, (408549/1000000)⟩, ⟨368, true, (115429/1000000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨467, true, (9023/62500)⟩, ⟨247, true, (5842/15625)⟩, ⟨347, true, (228717/1000000)⟩, ⟨267, true, (111143/1000000)⟩, ⟨678, true, (148899/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨279, false, (408549/1000000)⟩, ⟨368, true, (115429/1000000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨467, true, (9023/62500)⟩, ⟨247, true, (5842/15625)⟩, ⟨347, true, (228717/1000000)⟩, ⟨267, true, (111143/1000000)⟩, ⟨678, true, (148899/1000000)⟩, ⟨468, true, (166967/1000000)⟩, ⟨169, true, (80147/500000)⟩, ⟨567, true, (105751/1000000)⟩, ⟨156, true, (89009/250000)⟩, ⟨345, false, (55941/200000)⟩, ⟨13, true, (75679/200000)⟩, ⟨248, true, (85503/500000)⟩, ⟨489, true, (43881/125000)⟩, ⟨149, true, (4452/15625)⟩, ⟨359, true, (423607/1000000)⟩, ⟨245, true, (169367/500000)⟩, ⟨89, true, (560201/1000000)⟩, ⟨18, true, (369211/1000000)⟩, ⟨15, true, (75679/200000)⟩, ⟨49, true, (119477/250000)⟩, ⟨34, true, (394503/1000000)⟩, ⟨379, true, (135977/1000000)⟩, ⟨578, true, (68767/500000)⟩, ⟨146, true, (209071/1000000)⟩, ⟨456, true, (76367/500000)⟩, ⟨346, true, (161569/1000000)⟩, ⟨268, true, (121739/1000000)⟩, ⟨126, true, (95669/500000)⟩, ⟨279, true, (87681/500000)⟩, ⟨179, true, (6183/62500)⟩, ⟨357, true, (19463/100000)⟩, ⟨389, true, (58309/250000)⟩, ⟨139, true, (5321/15625)⟩, ⟨138, true, (75299/250000)⟩, ⟨48, true, (345979/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (144059/200000)⟩, ⟨249, true, (716627/1000000)⟩, ⟨137, true, (45457/125000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 34, 35, 37, 38, 41, 45, 49, 50, 54, 55, 56, 57, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [54, 71, 31, 4, 14, 15], ⟨478, true, (84047/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 69, 30, 31, 41, 17, 16], ⟨469, true, (349587/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [55, 70, 31, 32, 33, 34, 69], ⟨679, true, (103263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 29, 80, 31, 94, 41, 93], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [55, 74, 45, 37, 17, 25], ⟨17, true, (20067/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [56, 75, 46, 38, 17, 49], ⟨347, false, (114191/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 15, 82, 83, 45, 23], ⟨356, true, (176683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 77, 79, 81, 30, 96, 20], ⟨37, true, (4277/10000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (4277/10000)⟩, ⟨356, true, (176683/1000000)⟩, ⟨347, false, (114191/250000)⟩, ⟨17, true, (20067/100000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (103263/1000000)⟩, ⟨469, true, (349587/1000000)⟩, ⟨478, true, (84047/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 40, 79, 80, 45, 28, 27], ⟨78, true, (395121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [57, 41, 80, 81, 87, 45, 43], ⟨378, true, (16511/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 77, 79, 35, 49, 46, 45], ⟨137, true, (22993/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 78, 80, 36, 4, 12, 87], ⟨367, true, (107827/1000000)⟩⟩, ⟨.polynomial 52, [18, 9], ⟨249, true, (90157/125000)⟩⟩, ⟨.polynomial 53, [1, 23], ⟨135, true, (180107/250000)⟩⟩, ⟨.polynomial 54, [10, 102, 96], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 55, [103, 100, 23], ⟨48, true, (352967/1000000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (352967/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (180107/250000)⟩, ⟨249, true, (90157/125000)⟩, ⟨367, true, (107827/1000000)⟩, ⟨137, true, (22993/62500)⟩, ⟨378, true, (16511/100000)⟩, ⟨78, true, (395121/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [103, 11, 86], ⟨15, true, (38667/100000)⟩⟩, ⟨.polynomial 58, [19, 98, 10], ⟨235, true, (19747/50000)⟩⟩, ⟨.polynomial 86, [20, 24, 6], ⟨237, true, (344227/1000000)⟩⟩, ⟨.polynomial 92, [25, 48, 26], ⟨278, true, (381781/1000000)⟩⟩, ⟨.polynomial 2, [25, 44, 91], ⟨349, true, (228847/500000)⟩⟩, ⟨.polynomial 60, [98, 22, 89], ⟨138, true, (301429/1000000)⟩⟩, ⟨.polynomial 61, [99, 98, 31], ⟨139, true, (173147/500000)⟩⟩, ⟨.polynomial 62, [22, 94, 90], ⟨489, true, (177047/500000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (177047/500000)⟩, ⟨139, true, (173147/500000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨349, true, (228847/500000)⟩, ⟨278, true, (381781/1000000)⟩, ⟨237, true, (344227/1000000)⟩, ⟨235, true, (19747/50000)⟩, ⟨15, true, (38667/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [115, 10, 37, 6, 87], ⟨123, true, (125679/500000)⟩⟩, ⟨.polynomial 93, [38, 13, 17, 102, 68], ⟨36, true, (147259/1000000)⟩⟩, ⟨.polynomial 7, [106, 4, 104, 12, 70], ⟨358, true, (150999/1000000)⟩⟩, ⟨.polynomial 9, [105, 4, 6, 5, 71], ⟨389, true, (14751/62500)⟩⟩, ⟨.polynomial 12, [111, 4, 42, 44, 82], ⟨148, true, (284237/1000000)⟩⟩, ⟨.polynomial 88, [118, 104, 12, 109, 80], ⟨45, true, (264931/1000000)⟩⟩, ⟨.polynomial 13, [119, 100, 117, 16, 90], ⟨357, true, (3893/20000)⟩⟩, ⟨.polynomial 65, [44, 42, 14, 108, 82], ⟨16, true, (24777/125000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (24777/125000)⟩, ⟨357, true, (3893/20000)⟩, ⟨45, true, (264931/1000000)⟩, ⟨148, true, (284237/1000000)⟩, ⟨389, true, (14751/62500)⟩, ⟨358, true, (150999/1000000)⟩, ⟨36, true, (147259/1000000)⟩, ⟨123, true, (125679/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨16, true, (24777/125000)⟩, ⟨357, true, (3893/20000)⟩, ⟨45, true, (264931/1000000)⟩, ⟨148, true, (284237/1000000)⟩, ⟨389, true, (14751/62500)⟩, ⟨358, true, (150999/1000000)⟩, ⟨36, true, (147259/1000000)⟩, ⟨123, true, (125679/500000)⟩, ⟨489, true, (177047/500000)⟩, ⟨139, true, (173147/500000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨349, true, (228847/500000)⟩, ⟨278, true, (381781/1000000)⟩, ⟨237, true, (344227/1000000)⟩, ⟨15, true, (38667/100000)⟩, ⟨48, true, (352967/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (180107/250000)⟩, ⟨249, true, (90157/125000)⟩, ⟨137, true, (22993/62500)⟩, ⟨378, true, (16511/100000)⟩, ⟨78, true, (395121/1000000)⟩, ⟨37, true, (4277/10000)⟩, ⟨347, false, (114191/250000)⟩, ⟨26, true, (24097/200000)⟩, ⟨469, true, (349587/1000000)⟩, ⟨279, false, (408549/1000000)⟩, ⟨368, true, (115429/1000000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨467, true, (9023/62500)⟩, ⟨247, true, (5842/15625)⟩, ⟨169, true, (80147/500000)⟩, ⟨345, false, (55941/200000)⟩, ⟨13, true, (75679/200000)⟩, ⟨248, true, (85503/500000)⟩, ⟨359, true, (423607/1000000)⟩, ⟨245, true, (169367/500000)⟩, ⟨89, true, (560201/1000000)⟩, ⟨49, true, (119477/250000)⟩, ⟨379, true, (135977/1000000)⟩, ⟨456, true, (76367/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 32, 33, 34, 35, 36, 41, 44, 45, 46, 49, 50, 51, 54, 56, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [33, 69, 14, 19, 50], ⟨17, true, (41213/200000)⟩⟩, ⟨.polynomial 94, [14, 71, 31, 40, 24], ⟨279, true, (181391/1000000)⟩⟩, ⟨.polynomial 95, [32, 68, 14, 72, 28], ⟨478, true, (10751/62500)⟩⟩, ⟨.polynomial 89, [22, 73, 42, 74, 26], ⟨179, true, (10259/100000)⟩⟩, ⟨.polynomial 19, [83, 3, 78, 26, 82, 90, 54], ⟨47, true, (226269/1000000)⟩⟩, ⟨.polynomial 66, [22, 29, 19, 33, 38, 85, 67], ⟨126, true, (49479/250000)⟩⟩, ⟨.polynomial 67, [78, 34, 11, 87, 83, 86, 38], ⟨268, true, (4911/40000)⟩⟩, ⟨.polynomial 96, [23, 83, 88, 40, 94, 14, 50], ⟨26, true, (120763/1000000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (120763/1000000)⟩, ⟨268, true, (4911/40000)⟩, ⟨126, true, (49479/250000)⟩, ⟨47, true, (226269/1000000)⟩, ⟨179, true, (10259/100000)⟩, ⟨478, true, (10751/62500)⟩, ⟨279, true, (181391/1000000)⟩, ⟨17, true, (41213/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [10, 84, 48, 41, 95, 25, 51], ⟨56, true, (25907/125000)⟩⟩, ⟨.polynomial 90, [96, 28, 38, 42, 4, 85, 52], ⟨67, true, (76203/500000)⟩⟩, ⟨.polynomial 70, [97, 19, 35, 43, 48, 86, 53], ⟨69, true, (289781/1000000)⟩⟩, ⟨.polynomial 72, [45, 86, 19, 39, 29, 38, 62], ⟨346, true, (163929/1000000)⟩⟩, ⟨.polynomial 73, [48, 87, 92, 23, 93, 47, 67], ⟨456, true, (154051/1000000)⟩⟩, ⟨.polynomial 97, [46, 38, 22, 100, 98, 1, 74], ⟨146, true, (111461/500000)⟩⟩, ⟨.polynomial 98, [29, 82, 22, 100, 51, 87, 74], ⟨578, true, (17781/125000)⟩⟩, ⟨.polynomial 78, [18, 90, 25, 40, 92, 46, 58], ⟨689, true, (203491/1000000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (203491/1000000)⟩, ⟨578, true, (17781/125000)⟩, ⟨146, true, (111461/500000)⟩, ⟨456, true, (154051/1000000)⟩, ⟨346, true, (163929/1000000)⟩, ⟨69, true, (289781/1000000)⟩, ⟨67, true, (76203/500000)⟩, ⟨56, true, (25907/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [104, 12, 30, 55, 49, 84, 66], ⟨79, true, (22051/125000)⟩⟩, ⟨.polynomial 33, [34, 83, 27, 85, 22, 13, 62], ⟨379, true, (136711/1000000)⟩⟩, ⟨.polynomial 99, [10, 105, 99], ⟨24, true, (306763/1000000)⟩⟩, ⟨.polynomial 79, [25, 106, 7], ⟨34, true, (101047/250000)⟩⟩, ⟨.polynomial 35, [15, 3, 90], ⟨49, true, (495677/1000000)⟩⟩, ⟨.polynomial 36, [107, 20, 90], ⟨15, true, (78413/200000)⟩⟩, ⟨.polynomial 37, [108, 5, 90], ⟨59, true, (45301/125000)⟩⟩, ⟨.polynomial 81, [23, 107, 90], ⟨18, true, (48027/125000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (48027/125000)⟩, ⟨59, true, (45301/125000)⟩, ⟨15, true, (78413/200000)⟩, ⟨49, true, (495677/1000000)⟩, ⟨34, true, (101047/250000)⟩, ⟨24, true, (306763/1000000)⟩, ⟨379, true, (136711/1000000)⟩, ⟨79, true, (22051/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [108, 13, 8], ⟨89, true, (18321/31250)⟩⟩, ⟨.polynomial 83, [106, 105, 12], ⟨245, true, (340051/1000000)⟩⟩, ⟨.polynomial 41, [27, 8, 94], ⟨359, true, (424361/1000000)⟩⟩, ⟨.polynomial 91, [98, 97, 23], ⟨149, true, (28859/100000)⟩⟩, ⟨.polynomial 44, [25, 98, 94], ⟨489, true, (5594/15625)⟩⟩, ⟨.polynomial 85, [44, 94], ⟨248, true, (8723/50000)⟩⟩, ⟨.polynomial 48, [8], ⟨13, true, (78413/200000)⟩⟩, ⟨.polynomial 50, [48], ⟨345, false, (69893/250000)⟩⟩]
def state34 : List Endpoint := [⟨345, false, (69893/250000)⟩, ⟨13, true, (78413/200000)⟩, ⟨248, true, (8723/50000)⟩, ⟨489, true, (5594/15625)⟩, ⟨149, true, (28859/100000)⟩, ⟨359, true, (424361/1000000)⟩, ⟨245, true, (340051/1000000)⟩, ⟨89, true, (18321/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [95, 20, 119, 38, 10, 49, 106], ⟨156, true, (11231/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [96, 21, 120, 39, 119, 34, 106], ⟨567, true, (52877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [97, 22, 121, 40, 119, 43, 6], ⟨169, true, (4091/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [96, 110, 24, 41, 50, 112, 6], ⟨468, true, (17139/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [97, 111, 25, 42, 57, 56, 102], ⟨678, true, (76883/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [96, 106, 36, 123, 29, 117, 31], ⟨267, true, (112193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 107, 37, 124, 18, 117, 116], ⟨347, true, (230119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [97, 107, 22, 125, 20, 13, 57], ⟨247, true, (93947/250000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (93947/250000)⟩, ⟨347, true, (230119/1000000)⟩, ⟨267, true, (112193/1000000)⟩, ⟨678, true, (76883/500000)⟩, ⟨468, true, (17139/100000)⟩, ⟨169, true, (4091/25000)⟩, ⟨567, true, (52877/500000)⟩, ⟨156, true, (11231/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨247, true, (93947/250000)⟩, ⟨347, true, (230119/1000000)⟩, ⟨267, true, (112193/1000000)⟩, ⟨678, true, (76883/500000)⟩, ⟨468, true, (17139/100000)⟩, ⟨169, true, (4091/25000)⟩, ⟨567, true, (52877/500000)⟩, ⟨156, true, (11231/31250)⟩, ⟨345, false, (69893/250000)⟩, ⟨13, true, (78413/200000)⟩, ⟨248, true, (8723/50000)⟩, ⟨489, true, (5594/15625)⟩, ⟨149, true, (28859/100000)⟩, ⟨359, true, (424361/1000000)⟩, ⟨245, true, (340051/1000000)⟩, ⟨89, true, (18321/31250)⟩, ⟨18, true, (48027/125000)⟩, ⟨59, true, (45301/125000)⟩, ⟨15, true, (78413/200000)⟩, ⟨49, true, (495677/1000000)⟩, ⟨34, true, (101047/250000)⟩, ⟨24, true, (306763/1000000)⟩, ⟨379, true, (136711/1000000)⟩, ⟨79, true, (22051/125000)⟩, ⟨578, true, (17781/125000)⟩, ⟨146, true, (111461/500000)⟩, ⟨456, true, (154051/1000000)⟩, ⟨67, true, (76203/500000)⟩, ⟨56, true, (25907/125000)⟩, ⟨26, true, (120763/1000000)⟩, ⟨268, true, (4911/40000)⟩, ⟨126, true, (49479/250000)⟩, ⟨179, true, (10259/100000)⟩, ⟨279, true, (181391/1000000)⟩, ⟨16, true, (24777/125000)⟩, ⟨357, true, (3893/20000)⟩, ⟨389, true, (14751/62500)⟩, ⟨139, true, (173147/500000)⟩, ⟨138, true, (301429/1000000)⟩, ⟨237, true, (344227/1000000)⟩, ⟨48, true, (352967/1000000)⟩, ⟨135, true, (180107/250000)⟩, ⟨249, true, (90157/125000)⟩, ⟨137, true, (22993/62500)⟩, ⟨469, true, (349587/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 32, 33, 34, 36, 38, 40, 41, 44, 49, 50, 53, 55, 57, 58, 59, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [62, 72, 23, 90, 91, 26, 44], ⟨467, true, (2294/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [62, 72, 89, 35, 24, 33, 71], ⟨679, true, (13073/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [47, 5, 90, 29, 95, 41, 89], ⟨236, true, (125733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 28, 34, 88, 90, 84, 41], ⟨368, true, (57727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [61, 78, 37, 4, 61], ⟨279, false, (406649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [62, 79, 38, 5, 15, 16], ⟨478, true, (86107/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [62, 77, 36, 37, 48, 18, 17], ⟨469, true, (354693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [61, 80, 50, 42, 16, 25], ⟨17, true, (209847/1000000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (209847/1000000)⟩, ⟨469, true, (354693/1000000)⟩, ⟨478, true, (86107/500000)⟩, ⟨279, false, (406649/1000000)⟩, ⟨368, true, (57727/500000)⟩, ⟨236, true, (125733/1000000)⟩, ⟨679, true, (13073/125000)⟩, ⟨467, true, (2294/15625)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [62, 81, 51, 43, 16, 55], ⟨347, false, (227269/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 14, 88, 89, 50, 22], ⟨356, true, (8841/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 83, 85, 87, 30, 102, 19], ⟨37, true, (219029/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [62, 43, 85, 86, 51, 27, 26], ⟨78, true, (203859/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [63, 44, 86, 87, 93, 50, 48], ⟨378, true, (82867/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 83, 85, 37, 54, 51, 50], ⟨137, true, (73913/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 84, 86, 38, 4, 10, 93], ⟨367, true, (107849/1000000)⟩⟩, ⟨.polynomial 52, [17, 13], ⟨249, true, (723627/1000000)⟩⟩]
def state37 : List Endpoint := [⟨249, true, (723627/1000000)⟩, ⟨367, true, (107849/1000000)⟩, ⟨137, true, (73913/200000)⟩, ⟨378, true, (82867/500000)⟩, ⟨78, true, (203859/500000)⟩, ⟨37, true, (219029/500000)⟩, ⟨356, true, (8841/50000)⟩, ⟨347, false, (227269/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [1, 22], ⟨135, true, (720453/1000000)⟩⟩, ⟨.polynomial 55, [108, 105, 21], ⟨48, true, (35739/100000)⟩⟩, ⟨.polynomial 56, [108, 10, 91], ⟨15, true, (395847/1000000)⟩⟩, ⟨.polynomial 58, [16, 103, 9], ⟨235, true, (395553/1000000)⟩⟩, ⟨.polynomial 86, [17, 22, 5], ⟨237, true, (13831/40000)⟩⟩, ⟨.polynomial 92, [23, 51, 24], ⟨278, true, (194367/500000)⟩⟩, ⟨.polynomial 2, [23, 44, 96], ⟨349, true, (45983/100000)⟩⟩, ⟨.polynomial 60, [103, 19, 94], ⟨138, true, (150727/500000)⟩⟩]
def state38 : List Endpoint := [⟨138, true, (150727/500000)⟩, ⟨349, true, (45983/100000)⟩, ⟨278, true, (194367/500000)⟩, ⟨237, true, (13831/40000)⟩, ⟨235, true, (395553/1000000)⟩, ⟨15, true, (395847/1000000)⟩, ⟨48, true, (35739/100000)⟩, ⟨135, true, (720453/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [104, 103, 29], ⟨139, true, (8741/25000)⟩⟩, ⟨.polynomial 62, [19, 99, 95], ⟨489, true, (179107/500000)⟩⟩, ⟨.polynomial 63, [119, 9, 35, 6, 92], ⟨123, true, (25791/100000)⟩⟩, ⟨.polynomial 93, [36, 12, 16, 107, 73], ⟨36, true, (151729/1000000)⟩⟩, ⟨.polynomial 7, [111, 4, 109, 11, 75], ⟨358, true, (151007/1000000)⟩⟩, ⟨.polynomial 9, [110, 4, 6, 5, 76], ⟨389, true, (59339/250000)⟩⟩, ⟨.polynomial 10, [13, 109, 43, 110, 83], ⟨356, true, (22103/125000)⟩⟩, ⟨.polynomial 12, [117, 5, 41, 43, 88], ⟨148, true, (288751/1000000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (288751/1000000)⟩, ⟨356, true, (22103/125000)⟩, ⟨389, true, (59339/250000)⟩, ⟨358, true, (151007/1000000)⟩, ⟨36, true, (151729/1000000)⟩, ⟨123, true, (25791/100000)⟩, ⟨489, true, (179107/500000)⟩, ⟨139, true, (8741/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨148, true, (288751/1000000)⟩, ⟨356, true, (22103/125000)⟩, ⟨389, true, (59339/250000)⟩, ⟨358, true, (151007/1000000)⟩, ⟨36, true, (151729/1000000)⟩, ⟨123, true, (25791/100000)⟩, ⟨489, true, (179107/500000)⟩, ⟨139, true, (8741/25000)⟩, ⟨138, true, (150727/500000)⟩, ⟨349, true, (45983/100000)⟩, ⟨278, true, (194367/500000)⟩, ⟨237, true, (13831/40000)⟩, ⟨15, true, (395847/1000000)⟩, ⟨48, true, (35739/100000)⟩, ⟨135, true, (720453/1000000)⟩, ⟨249, true, (723627/1000000)⟩, ⟨137, true, (73913/200000)⟩, ⟨378, true, (82867/500000)⟩, ⟨78, true, (203859/500000)⟩, ⟨37, true, (219029/500000)⟩, ⟨347, false, (227269/500000)⟩, ⟨469, true, (354693/1000000)⟩, ⟨279, false, (406649/1000000)⟩, ⟨368, true, (57727/500000)⟩, ⟨236, true, (125733/1000000)⟩, ⟨467, true, (2294/15625)⟩, ⟨247, true, (93947/250000)⟩, ⟨567, true, (52877/500000)⟩, ⟨156, true, (11231/31250)⟩, ⟨345, false, (69893/250000)⟩, ⟨13, true, (78413/200000)⟩, ⟨359, true, (424361/1000000)⟩, ⟨245, true, (340051/1000000)⟩, ⟨89, true, (18321/31250)⟩, ⟨59, true, (45301/125000)⟩, ⟨49, true, (495677/1000000)⟩, ⟨24, true, (306763/1000000)⟩, ⟨379, true, (136711/1000000)⟩, ⟨456, true, (154051/1000000)⟩, ⟨56, true, (25907/125000)⟩, ⟨26, true, (120763/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 28, 29, 31, 32, 38, 39, 40, 41, 45, 46, 47, 49, 51, 53, 54, 58, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 88, [88, 74, 12, 79, 50], ⟨45, true, (66603/250000)⟩⟩, ⟨.polynomial 13, [89, 70, 87, 15, 60], ⟨357, true, (194653/1000000)⟩⟩, ⟨.polynomial 65, [32, 30, 14, 78, 52], ⟨16, true, (206387/1000000)⟩⟩, ⟨.polynomial 15, [33, 72, 15, 19, 53], ⟨17, true, (106117/500000)⟩⟩, ⟨.polynomial 94, [15, 74, 30, 41, 24], ⟨279, true, (45943/250000)⟩⟩, ⟨.polynomial 95, [31, 71, 15, 75, 27], ⟨478, true, (34969/200000)⟩⟩, ⟨.polynomial 89, [22, 76, 43, 77, 26], ⟨179, true, (20717/200000)⟩⟩, ⟨.polynomial 100, [83, 41, 82, 19, 14, 46, 69], ⟨169, true, (166047/1000000)⟩⟩]
def state40 : List Endpoint := [⟨169, true, (166047/1000000)⟩, ⟨179, true, (20717/200000)⟩, ⟨478, true, (34969/200000)⟩, ⟨279, true, (45943/250000)⟩, ⟨17, true, (106117/500000)⟩, ⟨16, true, (206387/1000000)⟩, ⟨357, true, (194653/1000000)⟩, ⟨45, true, (66603/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [87, 4, 82, 27, 86, 94, 58], ⟨47, true, (11531/50000)⟩⟩, ⟨.polynomial 66, [23, 49, 21, 33, 39, 89, 71], ⟨126, true, (100591/500000)⟩⟩, ⟨.polynomial 67, [82, 34, 13, 91, 87, 90, 39], ⟨268, true, (61497/500000)⟩⟩, ⟨.polynomial 96, [47, 87, 92, 41, 98, 16, 54], ⟨26, true, (123407/1000000)⟩⟩, ⟨.polynomial 68, [11, 88, 50, 42, 99, 26, 55], ⟨56, true, (211063/1000000)⟩⟩, ⟨.polynomial 90, [100, 29, 38, 43, 4, 89, 56], ⟨67, true, (157251/1000000)⟩⟩, ⟨.polynomial 70, [101, 21, 35, 44, 49, 90, 57], ⟨69, true, (30191/100000)⟩⟩, ⟨.polynomial 101, [28, 90, 21, 19, 50, 38, 71], ⟨346, true, (165743/1000000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (165743/1000000)⟩, ⟨69, true, (30191/100000)⟩, ⟨67, true, (157251/1000000)⟩, ⟨56, true, (211063/1000000)⟩, ⟨26, true, (123407/1000000)⟩, ⟨268, true, (61497/500000)⟩, ⟨126, true, (100591/500000)⟩, ⟨47, true, (11531/50000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 73, [48, 91, 96, 25, 97, 47, 71], ⟨456, true, (77291/500000)⟩⟩, ⟨.polynomial 97, [47, 38, 24, 104, 102, 1, 78], ⟨146, true, (28991/125000)⟩⟩, ⟨.polynomial 98, [31, 86, 24, 104, 51, 91, 78], ⟨578, true, (146133/1000000)⟩⟩, ⟨.polynomial 78, [19, 94, 27, 40, 96, 11, 62], ⟨689, true, (103481/500000)⟩⟩, ⟨.polynomial 32, [108, 13, 32, 57, 50, 88, 70], ⟨79, true, (180393/1000000)⟩⟩, ⟨.polynomial 33, [35, 87, 29, 89, 24, 14, 66], ⟨379, true, (136903/1000000)⟩⟩, ⟨.polynomial 102, [111, 86, 52], ⟨123, true, (133787/500000)⟩⟩, ⟨.polynomial 99, [11, 110, 104], ⟨24, true, (309407/1000000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (309407/1000000)⟩, ⟨123, true, (133787/500000)⟩, ⟨379, true, (136903/1000000)⟩, ⟨79, true, (180393/1000000)⟩, ⟨689, true, (103481/500000)⟩, ⟨578, true, (146133/1000000)⟩, ⟨146, true, (28991/125000)⟩, ⟨456, true, (77291/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 79, [28, 111, 8], ⟨34, true, (51309/125000)⟩⟩, ⟨.polynomial 35, [16, 4, 95], ⟨49, true, (504013/1000000)⟩⟩, ⟨.polynomial 36, [112, 22, 95], ⟨15, true, (199117/500000)⟩⟩, ⟨.polynomial 37, [113, 6, 95], ⟨59, true, (366393/1000000)⟩⟩, ⟨.polynomial 81, [25, 112, 95], ⟨18, true, (392387/1000000)⟩⟩, ⟨.polynomial 82, [113, 14, 9], ⟨89, true, (37617/62500)⟩⟩, ⟨.polynomial 83, [111, 110, 13], ⟨245, true, (170291/500000)⟩⟩, ⟨.polynomial 41, [29, 9, 99], ⟨359, true, (106139/250000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (106139/250000)⟩, ⟨245, true, (170291/500000)⟩, ⟨89, true, (37617/62500)⟩, ⟨18, true, (392387/1000000)⟩, ⟨59, true, (366393/1000000)⟩, ⟨15, true, (199117/500000)⟩, ⟨49, true, (504013/1000000)⟩, ⟨34, true, (51309/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨359, true, (106139/250000)⟩, ⟨245, true, (170291/500000)⟩, ⟨89, true, (37617/62500)⟩, ⟨18, true, (392387/1000000)⟩, ⟨59, true, (366393/1000000)⟩, ⟨15, true, (199117/500000)⟩, ⟨49, true, (504013/1000000)⟩, ⟨34, true, (51309/125000)⟩, ⟨24, true, (309407/1000000)⟩, ⟨123, true, (133787/500000)⟩, ⟨379, true, (136903/1000000)⟩, ⟨79, true, (180393/1000000)⟩, ⟨578, true, (146133/1000000)⟩, ⟨146, true, (28991/125000)⟩, ⟨456, true, (77291/500000)⟩, ⟨346, true, (165743/1000000)⟩, ⟨69, true, (30191/100000)⟩, ⟨67, true, (157251/1000000)⟩, ⟨56, true, (211063/1000000)⟩, ⟨26, true, (123407/1000000)⟩, ⟨268, true, (61497/500000)⟩, ⟨126, true, (100591/500000)⟩, ⟨169, true, (166047/1000000)⟩, ⟨179, true, (20717/200000)⟩, ⟨478, true, (34969/200000)⟩, ⟨279, true, (45943/250000)⟩, ⟨17, true, (106117/500000)⟩, ⟨16, true, (206387/1000000)⟩, ⟨357, true, (194653/1000000)⟩, ⟨356, true, (22103/125000)⟩, ⟨389, true, (59339/250000)⟩, ⟨36, true, (151729/1000000)⟩, ⟨138, true, (150727/500000)⟩, ⟨237, true, (13831/40000)⟩, ⟨48, true, (35739/100000)⟩, ⟨135, true, (720453/1000000)⟩, ⟨249, true, (723627/1000000)⟩, ⟨137, true, (73913/200000)⟩, ⟨378, true, (82867/500000)⟩, ⟨78, true, (203859/500000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 34, 36, 40, 43, 45, 46, 47, 48, 49, 50, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 42, [75, 74, 22], ⟨139, true, (352047/1000000)⟩⟩, ⟨.polynomial 91, [72, 71, 24], ⟨149, true, (57917/200000)⟩⟩, ⟨.polynomial 44, [26, 72, 68], ⟨489, true, (72169/200000)⟩⟩, ⟨.polynomial 85, [37, 68], ⟨248, true, (88323/500000)⟩⟩, ⟨.polynomial 48, [9], ⟨13, true, (199117/500000)⟩⟩, ⟨.polynomial 50, [40], ⟨345, false, (279547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 21, 92, 37, 11, 41, 79], ⟨156, true, (90263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 81, 23, 38, 41, 83, 4], ⟨468, true, (86951/500000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (86951/500000)⟩, ⟨156, true, (90263/250000)⟩, ⟨345, false, (279547/1000000)⟩, ⟨13, true, (199117/500000)⟩, ⟨248, true, (88323/500000)⟩, ⟨489, true, (72169/200000)⟩, ⟨149, true, (57917/200000)⟩, ⟨139, true, (352047/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [69, 82, 24, 39, 47, 46, 74], ⟨678, true, (78269/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 78, 35, 94, 28, 88, 30], ⟨267, true, (113047/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 79, 36, 95, 17, 88, 87], ⟨347, true, (57757/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 79, 22, 96, 19, 12, 47], ⟨247, true, (189003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 79, 95, 39, 23, 35, 78], ⟨679, true, (26301/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [54, 4, 96, 30, 101, 46, 95], ⟨236, true, (25187/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 27, 35, 94, 96, 90, 46], ⟨368, true, (1804/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [68, 85, 40, 3, 68], ⟨279, false, (404431/1000000)⟩⟩]
def state45 : List Endpoint := [⟨279, false, (404431/1000000)⟩, ⟨368, true, (1804/15625)⟩, ⟨236, true, (25187/200000)⟩, ⟨679, true, (26301/250000)⟩, ⟨247, true, (189003/500000)⟩, ⟨347, true, (57757/250000)⟩, ⟨267, true, (113047/1000000)⟩, ⟨678, true, (78269/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [68, 83, 36, 37, 52, 14, 13], ⟨469, true, (178287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [67, 10, 92, 46, 12, 22], ⟨16, true, (209987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [68, 87, 55, 46, 13, 23], ⟨17, true, (53481/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [69, 88, 56, 47, 13, 62], ⟨347, false, (453667/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 42, 94, 95, 55, 20], ⟨356, true, (88427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 90, 92, 93, 28, 108, 16], ⟨37, true, (110773/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 45, 92, 93, 108, 4, 38], ⟨67, true, (80223/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 46, 93, 94, 57, 26, 25], ⟨78, true, (41523/100000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (41523/100000)⟩, ⟨67, true, (80223/500000)⟩, ⟨37, true, (110773/250000)⟩, ⟨356, true, (88427/500000)⟩, ⟨347, false, (453667/1000000)⟩, ⟨17, true, (53481/250000)⟩, ⟨16, true, (209987/1000000)⟩, ⟨469, true, (178287/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [71, 47, 94, 95, 100, 56, 54], ⟨378, true, (2594/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 91, 93, 37, 60, 57, 24], ⟨137, true, (37111/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 92, 94, 38, 5, 11, 100], ⟨367, true, (53927/500000)⟩⟩, ⟨.polynomial 52, [17, 14], ⟨249, true, (725101/1000000)⟩⟩, ⟨.polynomial 53, [1, 68], ⟨135, true, (360229/500000)⟩⟩, ⟨.polynomial 55, [115, 112, 21], ⟨48, true, (179951/500000)⟩⟩, ⟨.polynomial 56, [115, 11, 99], ⟨15, true, (99981/250000)⟩⟩, ⟨.polynomial 86, [17, 21, 4], ⟨237, true, (86709/250000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (86709/250000)⟩, ⟨15, true, (99981/250000)⟩, ⟨48, true, (179951/500000)⟩, ⟨135, true, (360229/500000)⟩, ⟨249, true, (725101/1000000)⟩, ⟨367, true, (53927/500000)⟩, ⟨137, true, (37111/100000)⟩, ⟨378, true, (2594/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨237, true, (86709/250000)⟩, ⟨15, true, (99981/250000)⟩, ⟨48, true, (179951/500000)⟩, ⟨135, true, (360229/500000)⟩, ⟨249, true, (725101/1000000)⟩, ⟨367, true, (53927/500000)⟩, ⟨137, true, (37111/100000)⟩, ⟨378, true, (2594/15625)⟩, ⟨78, true, (41523/100000)⟩, ⟨67, true, (80223/500000)⟩, ⟨37, true, (110773/250000)⟩, ⟨347, false, (453667/1000000)⟩, ⟨469, true, (178287/500000)⟩, ⟨279, false, (404431/1000000)⟩, ⟨368, true, (1804/15625)⟩, ⟨236, true, (25187/200000)⟩, ⟨247, true, (189003/500000)⟩, ⟨347, true, (57757/250000)⟩, ⟨267, true, (113047/1000000)⟩, ⟨678, true, (78269/500000)⟩, ⟨468, true, (86951/500000)⟩, ⟨156, true, (90263/250000)⟩, ⟨13, true, (199117/500000)⟩, ⟨248, true, (88323/500000)⟩, ⟨489, true, (72169/200000)⟩, ⟨149, true, (57917/200000)⟩, ⟨139, true, (352047/1000000)⟩, ⟨359, true, (106139/250000)⟩, ⟨245, true, (170291/500000)⟩, ⟨89, true, (37617/62500)⟩, ⟨59, true, (366393/1000000)⟩, ⟨49, true, (504013/1000000)⟩, ⟨24, true, (309407/1000000)⟩, ⟨123, true, (133787/500000)⟩, ⟨379, true, (136903/1000000)⟩, ⟨456, true, (77291/500000)⟩, ⟨56, true, (211063/1000000)⟩, ⟨26, true, (123407/1000000)⟩, ⟨268, true, (61497/500000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨239, false, (73653/100000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 40, 41, 42, 46, 50, 51, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 92, [18, 38, 19], ⟨278, true, (392579/1000000)⟩⟩, ⟨.polynomial 2, [18, 35, 70], ⟨349, true, (460931/1000000)⟩⟩, ⟨.polynomial 60, [76, 16, 68], ⟨138, true, (18841/62500)⟩⟩, ⟨.polynomial 93, [25, 8, 13, 77, 44], ⟨36, true, (38451/250000)⟩⟩, ⟨.polynomial 7, [81, 1, 79, 7, 46], ⟨358, true, (4719/31250)⟩⟩, ⟨.polynomial 9, [80, 31, 3, 2, 47], ⟨389, true, (14883/62500)⟩⟩, ⟨.polynomial 10, [9, 79, 33, 80, 54], ⟨356, true, (35371/200000)⟩⟩, ⟨.polynomial 12, [87, 31, 30, 32, 59], ⟨148, true, (29137/100000)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (29137/100000)⟩, ⟨356, true, (35371/200000)⟩, ⟨389, true, (14883/62500)⟩, ⟨358, true, (4719/31250)⟩, ⟨36, true, (38451/250000)⟩, ⟨138, true, (18841/62500)⟩, ⟨349, true, (460931/1000000)⟩, ⟨278, true, (392579/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 88, [94, 80, 9, 85, 57], ⟨45, true, (26707/100000)⟩⟩, ⟨.polynomial 13, [95, 77, 93, 12, 67], ⟨357, true, (97327/500000)⟩⟩, ⟨.polynomial 65, [32, 31, 11, 84, 59], ⟨16, true, (21017/100000)⟩⟩, ⟨.polynomial 15, [33, 79, 12, 17, 60], ⟨17, true, (215367/1000000)⟩⟩, ⟨.polynomial 94, [12, 81, 28, 46, 23], ⟨279, true, (18517/100000)⟩⟩, ⟨.polynomial 95, [29, 78, 12, 82, 26], ⟨478, true, (88599/500000)⟩⟩, ⟨.polynomial 89, [20, 83, 48, 84, 25], ⟨179, true, (5207/50000)⟩⟩, ⟨.polynomial 100, [89, 45, 88, 16, 41, 51, 76], ⟨169, true, (84527/500000)⟩⟩]
def state49 : List Endpoint := [⟨169, true, (84527/500000)⟩, ⟨179, true, (5207/50000)⟩, ⟨478, true, (88599/500000)⟩, ⟨279, true, (18517/100000)⟩, ⟨17, true, (215367/1000000)⟩, ⟨16, true, (21017/100000)⟩, ⟨357, true, (97327/500000)⟩, ⟨45, true, (26707/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [93, 4, 88, 26, 92, 100, 65], ⟨47, true, (232757/1000000)⟩⟩, ⟨.polynomial 66, [20, 54, 18, 32, 39, 95, 78], ⟨126, true, (204751/1000000)⟩⟩, ⟨.polynomial 96, [50, 92, 97, 40, 103, 51, 60], ⟨26, true, (12579/100000)⟩⟩, ⟨.polynomial 68, [10, 93, 54, 41, 104, 22, 61], ⟨56, true, (212759/1000000)⟩⟩, ⟨.polynomial 70, [105, 46, 32, 42, 51, 94, 62], ⟨69, true, (307369/1000000)⟩⟩, ⟨.polynomial 103, [100, 18, 41, 54, 44, 95, 63], ⟨268, true, (63103/500000)⟩⟩, ⟨.polynomial 101, [24, 95, 46, 18, 53, 36, 77], ⟨346, true, (168427/1000000)⟩⟩, ⟨.polynomial 73, [51, 96, 101, 21, 102, 50, 77], ⟨456, true, (38703/250000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (38703/250000)⟩, ⟨346, true, (168427/1000000)⟩, ⟨268, true, (63103/500000)⟩, ⟨69, true, (307369/1000000)⟩, ⟨56, true, (212759/1000000)⟩, ⟨26, true, (12579/100000)⟩, ⟨126, true, (204751/1000000)⟩, ⟨47, true, (232757/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 97, [46, 36, 50, 109, 107, 1, 84], ⟨146, true, (118079/500000)⟩⟩, ⟨.polynomial 98, [27, 92, 49, 109, 54, 96, 84], ⟨578, true, (74231/500000)⟩⟩, ⟨.polynomial 78, [18, 99, 23, 38, 101, 10, 68], ⟨689, true, (8339/40000)⟩⟩, ⟨.polynomial 32, [113, 12, 28, 61, 49, 94, 76], ⟨79, true, (182199/1000000)⟩⟩, ⟨.polynomial 33, [31, 93, 25, 95, 23, 13, 72], ⟨379, true, (8563/62500)⟩⟩, ⟨.polynomial 102, [116, 92, 51], ⟨123, true, (273743/1000000)⟩⟩, ⟨.polynomial 99, [11, 115, 109], ⟨24, true, (31179/100000)⟩⟩, ⟨.polynomial 79, [27, 116, 8], ⟨34, true, (415231/1000000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (415231/1000000)⟩, ⟨24, true, (31179/100000)⟩, ⟨123, true, (273743/1000000)⟩, ⟨379, true, (8563/62500)⟩, ⟨79, true, (182199/1000000)⟩, ⟨689, true, (8339/40000)⟩, ⟨578, true, (74231/500000)⟩, ⟨146, true, (118079/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨34, true, (415231/1000000)⟩, ⟨24, true, (31179/100000)⟩, ⟨123, true, (273743/1000000)⟩, ⟨379, true, (8563/62500)⟩, ⟨79, true, (182199/1000000)⟩, ⟨689, true, (8339/40000)⟩, ⟨578, true, (74231/500000)⟩, ⟨146, true, (118079/500000)⟩, ⟨456, true, (38703/250000)⟩, ⟨346, true, (168427/1000000)⟩, ⟨268, true, (63103/500000)⟩, ⟨69, true, (307369/1000000)⟩, ⟨56, true, (212759/1000000)⟩, ⟨26, true, (12579/100000)⟩, ⟨126, true, (204751/1000000)⟩, ⟨47, true, (232757/1000000)⟩, ⟨169, true, (84527/500000)⟩, ⟨179, true, (5207/50000)⟩, ⟨478, true, (88599/500000)⟩, ⟨279, true, (18517/100000)⟩, ⟨17, true, (215367/1000000)⟩, ⟨16, true, (21017/100000)⟩, ⟨357, true, (97327/500000)⟩, ⟨356, true, (35371/200000)⟩, ⟨389, true, (14883/62500)⟩, ⟨358, true, (4719/31250)⟩, ⟨36, true, (38451/250000)⟩, ⟨138, true, (18841/62500)⟩, ⟨237, true, (86709/250000)⟩, ⟨48, true, (179951/500000)⟩, ⟨135, true, (360229/500000)⟩, ⟨249, true, (725101/1000000)⟩, ⟨137, true, (37111/100000)⟩, ⟨378, true, (2594/15625)⟩, ⟨78, true, (41523/100000)⟩, ⟨67, true, (80223/500000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨124, false, (431631970039/500000000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 32, 34, 35, 36, 38, 39, 40, 41, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [15, 4, 65], ⟨49, true, (126989/250000)⟩⟩, ⟨.polynomial 36, [81, 21, 65], ⟨15, true, (401367/1000000)⟩⟩, ⟨.polynomial 37, [82, 6, 65], ⟨59, true, (368199/1000000)⟩⟩, ⟨.polynomial 81, [24, 81, 65], ⟨18, true, (39617/100000)⟩⟩, ⟨.polynomial 82, [82, 15, 9], ⟨89, true, (152211/250000)⟩⟩, ⟨.polynomial 83, [80, 79, 13], ⟨245, true, (85203/250000)⟩⟩, ⟨.polynomial 41, [28, 9, 69], ⟨359, true, (212331/500000)⟩⟩, ⟨.polynomial 42, [77, 76, 23], ⟨139, true, (177527/500000)⟩⟩]
def state52 : List Endpoint := [⟨139, true, (177527/500000)⟩, ⟨359, true, (212331/500000)⟩, ⟨245, true, (85203/250000)⟩, ⟨89, true, (152211/250000)⟩, ⟨18, true, (39617/100000)⟩, ⟨59, true, (368199/1000000)⟩, ⟨15, true, (401367/1000000)⟩, ⟨49, true, (126989/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 91, [74, 73, 25], ⟨149, true, (14507/50000)⟩⟩, ⟨.polynomial 44, [27, 74, 70], ⟨489, true, (181599/500000)⟩⟩, ⟨.polynomial 45, [16, 73, 71], ⟨589, true, (167231/500000)⟩⟩, ⟨.polynomial 85, [40, 71], ⟨248, true, (5559/31250)⟩⟩, ⟨.polynomial 48, [10], ⟨13, true, (401367/1000000)⟩⟩, ⟨.polynomial 50, [43], ⟨345, false, (139771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 23, 95, 40, 12, 44, 82], ⟨156, true, (90549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 84, 26, 41, 44, 86, 5], ⟨468, true, (17533/100000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (17533/100000)⟩, ⟨156, true, (90549/250000)⟩, ⟨345, false, (139771/500000)⟩, ⟨13, true, (401367/1000000)⟩, ⟨248, true, (5559/31250)⟩, ⟨589, true, (167231/500000)⟩, ⟨489, true, (181599/500000)⟩, ⟨149, true, (14507/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [72, 85, 27, 42, 50, 49, 77], ⟨678, true, (39501/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 81, 37, 97, 30, 91, 31], ⟨267, true, (28477/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 82, 38, 98, 18, 91, 90], ⟨347, true, (57929/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 82, 23, 99, 20, 13, 50], ⟨247, true, (47467/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [72, 82, 98, 41, 24, 37, 81], ⟨679, true, (52749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 4, 99, 56, 104, 49, 98], ⟨236, true, (126073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 29, 36, 97, 99, 93, 49], ⟨368, true, (115457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [72, 88, 42, 3, 72], ⟨279, false, (402701/1000000)⟩⟩]
def state54 : List Endpoint := [⟨279, false, (402701/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨236, true, (126073/1000000)⟩, ⟨679, true, (52749/500000)⟩, ⟨247, true, (47467/125000)⟩, ⟨347, true, (57929/250000)⟩, ⟨267, true, (28477/250000)⟩, ⟨678, true, (39501/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [72, 86, 34, 38, 55, 15, 14], ⟨469, true, (89499/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [71, 10, 95, 48, 12, 23], ⟨16, true, (53043/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [72, 90, 58, 48, 13, 24], ⟨17, true, (216327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [73, 91, 59, 49, 13, 66], ⟨347, false, (452873/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 44, 97, 98, 58, 21], ⟨356, true, (176871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 93, 95, 96, 29, 111, 16], ⟨37, true, (222971/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [73, 47, 95, 96, 111, 4, 41], ⟨67, true, (40507/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 48, 96, 97, 60, 27, 26], ⟨78, true, (26183/62500)⟩⟩]
def state55 : List Endpoint := [⟨78, true, (26183/62500)⟩, ⟨67, true, (40507/250000)⟩, ⟨37, true, (222971/500000)⟩, ⟨356, true, (176871/1000000)⟩, ⟨347, false, (452873/1000000)⟩, ⟨17, true, (216327/1000000)⟩, ⟨16, true, (53043/250000)⟩, ⟨469, true, (89499/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [75, 49, 97, 98, 103, 59, 56], ⟨378, true, (5193/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 94, 96, 39, 63, 60, 25], ⟨137, true, (9299/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 95, 97, 40, 5, 11, 103], ⟨367, true, (107857/1000000)⟩⟩, ⟨.polynomial 52, [17, 14], ⟨249, true, (45391/62500)⟩⟩, ⟨.polynomial 53, [1, 72], ⟨135, true, (720461/1000000)⟩⟩, ⟨.polynomial 55, [118, 115, 21], ⟨48, true, (36133/100000)⟩⟩, ⟨.polynomial 56, [118, 11, 102], ⟨15, true, (402327/1000000)⟩⟩, ⟨.polynomial 86, [17, 21, 4], ⟨237, true, (173919/500000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (173919/500000)⟩, ⟨15, true, (402327/1000000)⟩, ⟨48, true, (36133/100000)⟩, ⟨135, true, (720461/1000000)⟩, ⟨249, true, (45391/62500)⟩, ⟨367, true, (107857/1000000)⟩, ⟨137, true, (9299/25000)⟩, ⟨378, true, (5193/31250)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨237, true, (173919/500000)⟩, ⟨15, true, (402327/1000000)⟩, ⟨48, true, (36133/100000)⟩, ⟨135, true, (720461/1000000)⟩, ⟨249, true, (45391/62500)⟩, ⟨367, true, (107857/1000000)⟩, ⟨137, true, (9299/25000)⟩, ⟨378, true, (5193/31250)⟩, ⟨78, true, (26183/62500)⟩, ⟨67, true, (40507/250000)⟩, ⟨37, true, (222971/500000)⟩, ⟨347, false, (452873/1000000)⟩, ⟨469, true, (89499/250000)⟩, ⟨279, false, (402701/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨236, true, (126073/1000000)⟩, ⟨247, true, (47467/125000)⟩, ⟨347, true, (57929/250000)⟩, ⟨267, true, (28477/250000)⟩, ⟨678, true, (39501/250000)⟩, ⟨468, true, (17533/100000)⟩, ⟨156, true, (90549/250000)⟩, ⟨13, true, (401367/1000000)⟩, ⟨248, true, (5559/31250)⟩, ⟨589, true, (167231/500000)⟩, ⟨489, true, (181599/500000)⟩, ⟨149, true, (14507/50000)⟩, ⟨139, true, (177527/500000)⟩, ⟨359, true, (212331/500000)⟩, ⟨245, true, (85203/250000)⟩, ⟨89, true, (152211/250000)⟩, ⟨59, true, (368199/1000000)⟩, ⟨49, true, (126989/250000)⟩, ⟨24, true, (31179/100000)⟩, ⟨123, true, (273743/1000000)⟩, ⟨379, true, (8563/62500)⟩, ⟨456, true, (38703/250000)⟩, ⟨268, true, (63103/500000)⟩, ⟨56, true, (212759/1000000)⟩, ⟨26, true, (12579/100000)⟩, ⟨357, true, (97327/500000)⟩, ⟨358, true, (4719/31250)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 42, 43, 48, 50, 52, 53, 62, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 92, [18, 37, 19], ⟨278, true, (199059/500000)⟩⟩, ⟨.polynomial 2, [18, 36, 71], ⟨349, true, (115431/250000)⟩⟩, ⟨.polynomial 60, [77, 16, 69], ⟨138, true, (301457/1000000)⟩⟩, ⟨.polynomial 93, [25, 8, 13, 78, 47], ⟨36, true, (38727/250000)⟩⟩, ⟨.polynomial 9, [80, 31, 2, 1, 49], ⟨389, true, (3732/15625)⟩⟩, ⟨.polynomial 10, [8, 79, 33, 80, 56], ⟨356, true, (22109/125000)⟩⟩, ⟨.polynomial 12, [87, 31, 29, 32, 61], ⟨148, true, (293413/1000000)⟩⟩, ⟨.polynomial 88, [94, 80, 8, 85, 59], ⟨45, true, (267457/1000000)⟩⟩]
def state57 : List Endpoint := [⟨45, true, (267457/1000000)⟩, ⟨148, true, (293413/1000000)⟩, ⟨356, true, (22109/125000)⟩, ⟨389, true, (3732/15625)⟩, ⟨36, true, (38727/250000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨349, true, (115431/250000)⟩, ⟨278, true, (199059/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [30, 29, 9, 83, 60], ⟨16, true, (53069/250000)⟩⟩, ⟨.polynomial 15, [31, 78, 10, 15, 61], ⟨17, true, (108569/500000)⟩⟩, ⟨.polynomial 94, [10, 80, 26, 45, 21], ⟨279, true, (23289/125000)⟩⟩, ⟨.polynomial 95, [27, 77, 10, 81, 24], ⟨478, true, (89819/500000)⟩⟩, ⟨.polynomial 89, [18, 82, 47, 83, 23], ⟨179, true, (104519/1000000)⟩⟩, ⟨.polynomial 100, [88, 44, 87, 14, 40, 51, 75], ⟨169, true, (34189/200000)⟩⟩, ⟨.polynomial 19, [92, 4, 87, 24, 91, 99, 66], ⟨47, true, (116983/500000)⟩⟩, ⟨.polynomial 66, [18, 54, 16, 30, 37, 94, 77], ⟨126, true, (207499/1000000)⟩⟩]
def state58 : List Endpoint := [⟨126, true, (207499/1000000)⟩, ⟨47, true, (116983/500000)⟩, ⟨169, true, (34189/200000)⟩, ⟨179, true, (104519/1000000)⟩, ⟨478, true, (89819/500000)⟩, ⟨279, true, (23289/125000)⟩, ⟨17, true, (108569/500000)⟩, ⟨16, true, (53069/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 96, [49, 91, 96, 38, 102, 50, 61], ⟨26, true, (127297/1000000)⟩⟩, ⟨.polynomial 68, [9, 92, 53, 39, 103, 20, 62], ⟨56, true, (213609/1000000)⟩⟩, ⟨.polynomial 70, [104, 45, 30, 40, 50, 93, 63], ⟨69, true, (310607/1000000)⟩⟩, ⟨.polynomial 103, [99, 16, 39, 53, 42, 94, 64], ⟨268, true, (128397/1000000)⟩⟩, ⟨.polynomial 101, [22, 94, 45, 16, 52, 34, 76], ⟨346, true, (84987/500000)⟩⟩, ⟨.polynomial 98, [23, 89, 46, 106, 51, 93, 81], ⟨578, true, (149669/1000000)⟩⟩, ⟨.polynomial 78, [15, 96, 19, 34, 98, 8, 67], ⟨689, true, (209577/1000000)⟩⟩, ⟨.polynomial 32, [110, 10, 24, 58, 45, 91, 75], ⟨79, true, (45811/250000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (45811/250000)⟩, ⟨689, true, (209577/1000000)⟩, ⟨578, true, (149669/1000000)⟩, ⟨346, true, (84987/500000)⟩, ⟨268, true, (128397/1000000)⟩, ⟨69, true, (310607/1000000)⟩, ⟨56, true, (213609/1000000)⟩, ⟨26, true, (127297/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [27, 90, 21, 92, 65, 11, 71], ⟨379, true, (137079/1000000)⟩⟩, ⟨.polynomial 104, [54, 2, 104, 50, 105, 49, 78], ⟨456, true, (155703/1000000)⟩⟩, ⟨.polynomial 102, [114, 90, 48], ⟨123, true, (69219/250000)⟩⟩, ⟨.polynomial 99, [10, 113, 107], ⟨24, true, (313297/1000000)⟩⟩, ⟨.polynomial 79, [24, 114, 7], ⟨34, true, (208941/500000)⟩⟩, ⟨.polynomial 35, [14, 5, 99], ⟨49, true, (51021/100000)⟩⟩, ⟨.polynomial 36, [115, 20, 99], ⟨15, true, (201569/500000)⟩⟩, ⟨.polynomial 37, [116, 7, 99], ⟨59, true, (92311/250000)⟩⟩]
def state60 : List Endpoint := [⟨59, true, (92311/250000)⟩, ⟨15, true, (201569/500000)⟩, ⟨49, true, (51021/100000)⟩, ⟨34, true, (208941/500000)⟩, ⟨24, true, (313297/1000000)⟩, ⟨123, true, (69219/250000)⟩, ⟨456, true, (155703/1000000)⟩, ⟨379, true, (137079/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨59, true, (92311/250000)⟩, ⟨15, true, (201569/500000)⟩, ⟨49, true, (51021/100000)⟩, ⟨34, true, (208941/500000)⟩, ⟨24, true, (313297/1000000)⟩, ⟨123, true, (69219/250000)⟩, ⟨456, true, (155703/1000000)⟩, ⟨379, true, (137079/1000000)⟩, ⟨79, true, (45811/250000)⟩, ⟨689, true, (209577/1000000)⟩, ⟨578, true, (149669/1000000)⟩, ⟨346, true, (84987/500000)⟩, ⟨268, true, (128397/1000000)⟩, ⟨69, true, (310607/1000000)⟩, ⟨56, true, (213609/1000000)⟩, ⟨26, true, (127297/1000000)⟩, ⟨126, true, (207499/1000000)⟩, ⟨169, true, (34189/200000)⟩, ⟨179, true, (104519/1000000)⟩, ⟨478, true, (89819/500000)⟩, ⟨279, true, (23289/125000)⟩, ⟨17, true, (108569/500000)⟩, ⟨16, true, (53069/250000)⟩, ⟨356, true, (22109/125000)⟩, ⟨389, true, (3732/15625)⟩, ⟨36, true, (38727/250000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨237, true, (173919/500000)⟩, ⟨48, true, (36133/100000)⟩, ⟨135, true, (720461/1000000)⟩, ⟨249, true, (45391/62500)⟩, ⟨137, true, (9299/25000)⟩, ⟨378, true, (5193/31250)⟩, ⟨78, true, (26183/62500)⟩, ⟨67, true, (40507/250000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨357, true, (97327/500000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨145, false, (247918892221/500000000000)⟩, ⟨139, false, (301054996813/500000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 34, 35, 36, 38, 39, 40, 41, 46, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 81, [22, 78, 62], ⟨18, true, (99569/250000)⟩⟩, ⟨.polynomial 82, [79, 14, 10], ⟨89, true, (9581/15625)⟩⟩, ⟨.polynomial 83, [77, 76, 8], ⟨245, true, (341703/1000000)⟩⟩, ⟨.polynomial 41, [39, 10, 66], ⟨359, true, (424733/1000000)⟩⟩, ⟨.polynomial 42, [74, 73, 21], ⟨139, true, (71389/200000)⟩⟩, ⟨.polynomial 91, [71, 70, 23], ⟨149, true, (290519/1000000)⟩⟩, ⟨.polynomial 44, [25, 71, 67], ⟨489, true, (182819/500000)⟩⟩, ⟨.polynomial 45, [17, 70, 68], ⟨589, true, (335669/1000000)⟩⟩]
def state61 : List Endpoint := [⟨589, true, (335669/1000000)⟩, ⟨489, true, (182819/500000)⟩, ⟨149, true, (290519/1000000)⟩, ⟨139, true, (71389/200000)⟩, ⟨359, true, (424733/1000000)⟩, ⟨245, true, (341703/1000000)⟩, ⟨89, true, (9581/15625)⟩, ⟨18, true, (99569/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 85, [36, 68], ⟨248, true, (178593/1000000)⟩⟩, ⟨.polynomial 48, [10], ⟨13, true, (201569/500000)⟩⟩, ⟨.polynomial 50, [39], ⟨345, false, (279539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 22, 92, 36, 12, 40, 79], ⟨156, true, (181429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 81, 25, 37, 40, 83, 5], ⟨468, true, (88167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [69, 82, 26, 38, 46, 45, 74], ⟨678, true, (79393/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 78, 35, 94, 29, 88, 30], ⟨267, true, (28631/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 79, 36, 95, 18, 88, 87], ⟨347, true, (232099/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (232099/1000000)⟩, ⟨267, true, (28631/250000)⟩, ⟨678, true, (79393/500000)⟩, ⟨468, true, (88167/500000)⟩, ⟨156, true, (181429/500000)⟩, ⟨345, false, (279539/1000000)⟩, ⟨13, true, (201569/500000)⟩, ⟨248, true, (178593/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 79, 24, 96, 20, 13, 46], ⟨247, true, (47633/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 79, 95, 39, 25, 35, 78], ⟨679, true, (4227/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 4, 96, 52, 101, 45, 95], ⟨236, true, (31551/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 84, 39, 2, 69], ⟨279, false, (401373/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [69, 82, 32, 36, 50, 14, 13], ⟨469, true, (359233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [68, 9, 91, 44, 11, 22], ⟨16, true, (213419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [69, 86, 53, 58, 12, 23], ⟨17, true, (2721/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [70, 87, 54, 59, 12, 63], ⟨347, false, (113109/250000)⟩⟩]
def state63 : List Endpoint := [⟨347, false, (113109/250000)⟩, ⟨17, true, (2721/12500)⟩, ⟨16, true, (213419/1000000)⟩, ⟨469, true, (359233/1000000)⟩, ⟨279, false, (401373/1000000)⟩, ⟨236, true, (31551/250000)⟩, ⟨679, true, (4227/40000)⟩, ⟨247, true, (47633/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 41, 93, 94, 53, 20], ⟨356, true, (176883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 89, 91, 92, 28, 107, 15], ⟨37, true, (223773/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 44, 91, 92, 107, 4, 39], ⟨67, true, (40739/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [71, 45, 92, 93, 55, 26, 25], ⟨78, true, (421099/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [72, 46, 93, 94, 99, 54, 52], ⟨378, true, (83163/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 90, 92, 39, 58, 55, 24], ⟨137, true, (372483/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 91, 93, 40, 5, 65, 99], ⟨367, true, (107859/1000000)⟩⟩, ⟨.polynomial 52, [16, 13], ⟨249, true, (727049/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (727049/1000000)⟩, ⟨367, true, (107859/1000000)⟩, ⟨137, true, (372483/1000000)⟩, ⟨378, true, (83163/500000)⟩, ⟨78, true, (421099/1000000)⟩, ⟨67, true, (40739/250000)⟩, ⟨37, true, (223773/500000)⟩, ⟨356, true, (176883/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨249, true, (727049/1000000)⟩, ⟨367, true, (107859/1000000)⟩, ⟨137, true, (372483/1000000)⟩, ⟨378, true, (83163/500000)⟩, ⟨78, true, (421099/1000000)⟩, ⟨67, true, (40739/250000)⟩, ⟨37, true, (223773/500000)⟩, ⟨356, true, (176883/1000000)⟩, ⟨347, false, (113109/250000)⟩, ⟨17, true, (2721/12500)⟩, ⟨469, true, (359233/1000000)⟩, ⟨279, false, (401373/1000000)⟩, ⟨236, true, (31551/250000)⟩, ⟨247, true, (47633/125000)⟩, ⟨347, true, (232099/1000000)⟩, ⟨267, true, (28631/250000)⟩, ⟨678, true, (79393/500000)⟩, ⟨468, true, (88167/500000)⟩, ⟨156, true, (181429/500000)⟩, ⟨13, true, (201569/500000)⟩, ⟨248, true, (178593/1000000)⟩, ⟨589, true, (335669/1000000)⟩, ⟨489, true, (182819/500000)⟩, ⟨149, true, (290519/1000000)⟩, ⟨139, true, (71389/200000)⟩, ⟨245, true, (341703/1000000)⟩, ⟨89, true, (9581/15625)⟩, ⟨59, true, (92311/250000)⟩, ⟨49, true, (51021/100000)⟩, ⟨24, true, (313297/1000000)⟩, ⟨123, true, (69219/250000)⟩, ⟨456, true, (155703/1000000)⟩, ⟨379, true, (137079/1000000)⟩, ⟨268, true, (128397/1000000)⟩, ⟨56, true, (213609/1000000)⟩, ⟨26, true, (127297/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨12, false, (86996355773/400000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252081107779/500000000000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 36, 37, 38, 39, 44, 46, 47, 58, 67, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [1, 38], ⟨135, true, (720463/1000000)⟩⟩, ⟨.polynomial 55, [81, 78, 18], ⟨48, true, (181167/500000)⟩⟩, ⟨.polynomial 56, [81, 11, 65], ⟨15, true, (2523/6250)⟩⟩, ⟨.polynomial 86, [15, 18, 4], ⟨237, true, (348587/1000000)⟩⟩, ⟨.polynomial 92, [19, 37, 20], ⟨278, true, (401707/1000000)⟩⟩, ⟨.polynomial 2, [19, 37, 69], ⟨349, true, (231089/500000)⟩⟩, ⟨.polynomial 93, [25, 7, 12, 75, 46], ⟨36, true, (155531/1000000)⟩⟩, ⟨.polynomial 7, [79, 43, 77, 6, 48], ⟨358, true, (151009/1000000)⟩⟩]
def state65 : List Endpoint := [⟨358, true, (151009/1000000)⟩, ⟨36, true, (155531/1000000)⟩, ⟨349, true, (231089/500000)⟩, ⟨278, true, (401707/1000000)⟩, ⟨237, true, (348587/1000000)⟩, ⟨15, true, (2523/6250)⟩, ⟨48, true, (181167/500000)⟩, ⟨135, true, (720463/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [78, 32, 2, 44, 49], ⟨389, true, (119641/500000)⟩⟩, ⟨.polynomial 12, [84, 31, 29, 32, 58], ⟨148, true, (295299/1000000)⟩⟩, ⟨.polynomial 88, [91, 77, 7, 82, 56], ⟨45, true, (10707/40000)⟩⟩, ⟨.polynomial 13, [92, 74, 90, 10, 64], ⟨357, true, (38931/200000)⟩⟩, ⟨.polynomial 65, [31, 30, 9, 81, 58], ⟨16, true, (213477/1000000)⟩⟩, ⟨.polynomial 15, [32, 76, 10, 15, 59], ⟨17, true, (218159/1000000)⟩⟩, ⟨.polynomial 94, [10, 78, 27, 46, 22], ⟨279, true, (46777/250000)⟩⟩, ⟨.polynomial 95, [28, 75, 10, 79, 26], ⟨478, true, (181371/1000000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (181371/1000000)⟩, ⟨279, true, (46777/250000)⟩, ⟨17, true, (218159/1000000)⟩, ⟨16, true, (213477/1000000)⟩, ⟨357, true, (38931/200000)⟩, ⟨45, true, (10707/40000)⟩, ⟨148, true, (295299/1000000)⟩, ⟨389, true, (119641/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 89, [18, 80, 48, 81, 24], ⟨179, true, (52371/500000)⟩⟩, ⟨.polynomial 100, [86, 44, 85, 14, 41, 51, 73], ⟨169, true, (172023/1000000)⟩⟩, ⟨.polynomial 19, [90, 4, 85, 24, 89, 97, 64], ⟨47, true, (4693/20000)⟩⟩, ⟨.polynomial 66, [18, 54, 16, 31, 38, 92, 75], ⟨126, true, (209211/1000000)⟩⟩, ⟨.polynomial 96, [49, 89, 94, 39, 100, 50, 61], ⟨26, true, (32031/250000)⟩⟩, ⟨.polynomial 68, [10, 90, 52, 40, 101, 20, 62], ⟨56, true, (53629/250000)⟩⟩, ⟨.polynomial 70, [102, 46, 32, 41, 50, 91, 63], ⟨69, true, (39089/125000)⟩⟩, ⟨.polynomial 103, [97, 59, 40, 53, 43, 92, 64], ⟨268, true, (25927/200000)⟩⟩]
def state67 : List Endpoint := [⟨268, true, (25927/200000)⟩, ⟨69, true, (39089/125000)⟩, ⟨56, true, (53629/250000)⟩, ⟨26, true, (32031/250000)⟩, ⟨126, true, (209211/1000000)⟩, ⟨47, true, (4693/20000)⟩, ⟨169, true, (172023/1000000)⟩, ⟨179, true, (52371/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 101, [22, 92, 46, 17, 52, 61, 74], ⟨346, true, (2673/15625)⟩⟩, ⟨.polynomial 97, [44, 35, 49, 105, 103, 0, 80], ⟨146, true, (240527/1000000)⟩⟩, ⟨.polynomial 98, [24, 88, 48, 105, 52, 92, 80], ⟨578, true, (150543/1000000)⟩⟩, ⟨.polynomial 78, [17, 95, 63, 37, 97, 9, 68], ⟨689, true, (210477/1000000)⟩⟩, ⟨.polynomial 32, [109, 11, 25, 60, 47, 90, 74], ⟨79, true, (36769/200000)⟩⟩, ⟨.polynomial 33, [28, 89, 65, 91, 21, 12, 72], ⟨379, true, (137121/1000000)⟩⟩, ⟨.polynomial 104, [55, 2, 103, 52, 104, 51, 77], ⟨456, true, (31331/200000)⟩⟩, ⟨.polynomial 102, [113, 89, 50], ⟨123, true, (278647/1000000)⟩⟩]
def state68 : List Endpoint := [⟨123, true, (278647/1000000)⟩, ⟨456, true, (31331/200000)⟩, ⟨379, true, (137121/1000000)⟩, ⟨79, true, (36769/200000)⟩, ⟨689, true, (210477/1000000)⟩, ⟨578, true, (150543/1000000)⟩, ⟨146, true, (240527/1000000)⟩, ⟨346, true, (2673/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨123, true, (278647/1000000)⟩, ⟨456, true, (31331/200000)⟩, ⟨379, true, (137121/1000000)⟩, ⟨79, true, (36769/200000)⟩, ⟨689, true, (210477/1000000)⟩, ⟨578, true, (150543/1000000)⟩, ⟨146, true, (240527/1000000)⟩, ⟨346, true, (2673/15625)⟩, ⟨268, true, (25927/200000)⟩, ⟨69, true, (39089/125000)⟩, ⟨56, true, (53629/250000)⟩, ⟨26, true, (32031/250000)⟩, ⟨126, true, (209211/1000000)⟩, ⟨47, true, (4693/20000)⟩, ⟨169, true, (172023/1000000)⟩, ⟨179, true, (52371/500000)⟩, ⟨478, true, (181371/1000000)⟩, ⟨279, true, (46777/250000)⟩, ⟨17, true, (218159/1000000)⟩, ⟨16, true, (213477/1000000)⟩, ⟨357, true, (38931/200000)⟩, ⟨389, true, (119641/500000)⟩, ⟨36, true, (155531/1000000)⟩, ⟨237, true, (348587/1000000)⟩, ⟨48, true, (181167/500000)⟩, ⟨135, true, (720463/1000000)⟩, ⟨249, true, (727049/1000000)⟩, ⟨137, true, (372483/1000000)⟩, ⟨378, true, (83163/500000)⟩, ⟨78, true, (421099/1000000)⟩, ⟨67, true, (40739/250000)⟩, ⟨356, true, (176883/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨567, true, (52877/500000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨149, false, (56171005421/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨128, false, (408288863839/500000000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨24, false, (1034726934437/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 30, 31, 32, 34, 35, 36, 37, 39, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [11, 74, 68], ⟨24, true, (78531/250000)⟩⟩, ⟨.polynomial 79, [23, 75, 8], ⟨34, true, (419603/1000000)⟩⟩, ⟨.polynomial 35, [15, 5, 61], ⟨49, true, (102299/200000)⟩⟩, ⟨.polynomial 36, [76, 21, 61], ⟨15, true, (404159/1000000)⟩⟩, ⟨.polynomial 37, [77, 7, 61], ⟨59, true, (73969/200000)⟩⟩, ⟨.polynomial 81, [24, 76, 61], ⟨18, true, (399477/1000000)⟩⟩, ⟨.polynomial 82, [77, 15, 10], ⟨89, true, (616189/1000000)⟩⟩, ⟨.polynomial 83, [75, 74, 8], ⟨245, true, (68531/200000)⟩⟩]
def state69 : List Endpoint := [⟨245, true, (68531/200000)⟩, ⟨89, true, (616189/1000000)⟩, ⟨18, true, (399477/1000000)⟩, ⟨59, true, (73969/200000)⟩, ⟨15, true, (404159/1000000)⟩, ⟨49, true, (102299/200000)⟩, ⟨34, true, (419603/1000000)⟩, ⟨24, true, (78531/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 105, [15, 72, 14], ⟨134, true, (504599/1000000)⟩⟩, ⟨.polynomial 42, [73, 72, 23], ⟨139, true, (358023/1000000)⟩⟩, ⟨.polynomial 91, [70, 69, 25], ⟨149, true, (145371/500000)⟩⟩, ⟨.polynomial 44, [27, 70, 66], ⟨489, true, (367371/1000000)⟩⟩, ⟨.polynomial 45, [17, 69, 67], ⟨589, true, (336543/1000000)⟩⟩, ⟨.polynomial 85, [37, 67], ⟨248, true, (17909/100000)⟩⟩, ⟨.polynomial 48, [10], ⟨13, true, (404159/1000000)⟩⟩, ⟨.polynomial 49, [6], ⟨145, false, (495401/1000000)⟩⟩]
def state70 : List Endpoint := [⟨145, false, (495401/1000000)⟩, ⟨13, true, (404159/1000000)⟩, ⟨248, true, (17909/100000)⟩, ⟨589, true, (336543/1000000)⟩, ⟨489, true, (367371/1000000)⟩, ⟨149, true, (145371/500000)⟩, ⟨139, true, (358023/1000000)⟩, ⟨134, true, (504599/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [41], ⟨345, false, (279537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 24, 91, 39, 13, 42, 79], ⟨156, true, (181639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 81, 27, 40, 42, 83, 6], ⟨468, true, (88497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 82, 28, 41, 48, 47, 74], ⟨678, true, (31857/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 78, 38, 93, 31, 87, 32], ⟨267, true, (114891/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 78, 24, 94, 20, 13, 47], ⟨247, true, (95487/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 78, 93, 41, 25, 37, 77], ⟨679, true, (52889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 3, 94, 53, 99, 46, 93], ⟨236, true, (126301/1000000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (126301/1000000)⟩, ⟨679, true, (52889/500000)⟩, ⟨247, true, (95487/250000)⟩, ⟨267, true, (114891/1000000)⟩, ⟨678, true, (31857/200000)⟩, ⟨468, true, (88497/500000)⟩, ⟨156, true, (181639/500000)⟩, ⟨345, false, (279537/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 83, 41, 2, 69], ⟨279, false, (400489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [69, 81, 33, 37, 51, 14, 13], ⟨469, true, (72013/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [68, 8, 90, 57, 11, 22], ⟨16, true, (53539/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [69, 85, 54, 47, 12, 23], ⟨17, true, (218477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [70, 86, 55, 48, 11, 65], ⟨347, false, (452167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 87, 89, 90, 27, 104, 14], ⟨37, true, (224273/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 45, 89, 90, 104, 3, 39], ⟨67, true, (32709/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 46, 90, 91, 55, 25, 24], ⟨78, true, (211279/500000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (211279/500000)⟩, ⟨67, true, (32709/200000)⟩, ⟨37, true, (224273/500000)⟩, ⟨347, false, (452167/1000000)⟩, ⟨17, true, (218477/1000000)⟩, ⟨16, true, (53539/250000)⟩, ⟨469, true, (72013/200000)⟩, ⟨279, false, (400489/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 47, 91, 92, 97, 64, 53], ⟨378, true, (33283/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 88, 92, 49, 40, 66, 96], ⟨367, true, (107919/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 89, 91, 39, 59, 66, 24], ⟨137, true, (233/625)⟩⟩, ⟨.polynomial 52, [14, 12], ⟨249, true, (727519/1000000)⟩⟩, ⟨.polynomial 53, [2, 70], ⟨135, true, (720523/1000000)⟩⟩, ⟨.polynomial 55, [111, 108, 18], ⟨48, true, (181497/500000)⟩⟩, ⟨.polynomial 56, [111, 10, 96], ⟨15, true, (404477/1000000)⟩⟩, ⟨.polynomial 86, [15, 18, 5], ⟨237, true, (349111/1000000)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (349111/1000000)⟩, ⟨15, true, (404477/1000000)⟩, ⟨48, true, (181497/500000)⟩, ⟨135, true, (720523/1000000)⟩, ⟨249, true, (727519/1000000)⟩, ⟨137, true, (233/625)⟩, ⟨367, true, (107919/1000000)⟩, ⟨378, true, (33283/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨237, true, (349111/1000000)⟩, ⟨15, true, (404477/1000000)⟩, ⟨48, true, (181497/500000)⟩, ⟨135, true, (720523/1000000)⟩, ⟨249, true, (727519/1000000)⟩, ⟨137, true, (233/625)⟩, ⟨367, true, (107919/1000000)⟩, ⟨378, true, (33283/200000)⟩, ⟨78, true, (211279/500000)⟩, ⟨67, true, (32709/200000)⟩, ⟨37, true, (224273/500000)⟩, ⟨347, false, (452167/1000000)⟩, ⟨469, true, (72013/200000)⟩, ⟨279, false, (400489/1000000)⟩, ⟨236, true, (126301/1000000)⟩, ⟨247, true, (95487/250000)⟩, ⟨267, true, (114891/1000000)⟩, ⟨678, true, (31857/200000)⟩, ⟨468, true, (88497/500000)⟩, ⟨156, true, (181639/500000)⟩, ⟨13, true, (404159/1000000)⟩, ⟨248, true, (17909/100000)⟩, ⟨589, true, (336543/1000000)⟩, ⟨489, true, (367371/1000000)⟩, ⟨149, true, (145371/500000)⟩, ⟨139, true, (358023/1000000)⟩, ⟨134, true, (504599/1000000)⟩, ⟨245, true, (68531/200000)⟩, ⟨89, true, (616189/1000000)⟩, ⟨59, true, (73969/200000)⟩, ⟨49, true, (102299/200000)⟩, ⟨24, true, (78531/250000)⟩, ⟨123, true, (278647/1000000)⟩, ⟨379, true, (137121/1000000)⟩, ⟨268, true, (25927/200000)⟩, ⟨56, true, (53629/250000)⟩, ⟨26, true, (32031/250000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨289, false, (875437/1000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨49, false, (414258448803/500000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨35, false, (861093/1000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565125952339/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 42, 48, 50, 51, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 92, [16, 34, 17], ⟨278, true, (403811/1000000)⟩⟩, ⟨.polynomial 93, [21, 7, 11, 66, 41], ⟨36, true, (155947/1000000)⟩⟩, ⟨.polynomial 7, [69, 39, 68, 5, 43], ⟨358, true, (18877/125000)⟩⟩, ⟨.polynomial 12, [73, 26, 24, 27, 50], ⟨148, true, (74157/250000)⟩⟩, ⟨.polynomial 13, [80, 63, 78, 7, 55], ⟨357, true, (194663/1000000)⟩⟩, ⟨.polynomial 65, [25, 24, 6, 70, 50], ⟨16, true, (214191/1000000)⟩⟩, ⟨.polynomial 15, [26, 65, 7, 11, 51], ⟨17, true, (218763/1000000)⟩⟩, ⟨.polynomial 94, [7, 67, 22, 40, 18], ⟨279, true, (18763/100000)⟩⟩]
def state74 : List Endpoint := [⟨279, true, (18763/100000)⟩, ⟨17, true, (218763/1000000)⟩, ⟨16, true, (214191/1000000)⟩, ⟨357, true, (194663/1000000)⟩, ⟨148, true, (74157/250000)⟩, ⟨358, true, (18877/125000)⟩, ⟨36, true, (155947/1000000)⟩, ⟨278, true, (403811/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 95, [23, 64, 7, 68, 21], ⟨478, true, (36493/200000)⟩⟩, ⟨.polynomial 89, [14, 69, 42, 70, 20], ⟨179, true, (52439/500000)⟩⟩, ⟨.polynomial 100, [75, 39, 74, 11, 35, 45, 64], ⟨169, true, (172819/1000000)⟩⟩, ⟨.polynomial 19, [78, 4, 74, 21, 37, 85, 56], ⟨47, true, (235119/1000000)⟩⟩, ⟨.polynomial 66, [15, 48, 13, 26, 32, 80, 66], ⟨126, true, (42037/200000)⟩⟩, ⟨.polynomial 96, [44, 78, 82, 33, 88, 45, 54], ⟨26, true, (128591/1000000)⟩⟩, ⟨.polynomial 70, [89, 39, 26, 34, 44, 79, 55], ⟨69, true, (39249/125000)⟩⟩, ⟨.polynomial 103, [84, 52, 33, 47, 36, 80, 56], ⟨268, true, (130387/1000000)⟩⟩]
def state75 : List Endpoint := [⟨268, true, (130387/1000000)⟩, ⟨69, true, (39249/125000)⟩, ⟨26, true, (128591/1000000)⟩, ⟨126, true, (42037/200000)⟩, ⟨47, true, (235119/1000000)⟩, ⟨169, true, (172819/1000000)⟩, ⟨179, true, (52439/500000)⟩, ⟨478, true, (36493/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 101, [18, 80, 39, 14, 46, 54, 64], ⟨346, true, (34359/200000)⟩⟩, ⟨.polynomial 97, [37, 29, 42, 92, 90, 0, 70], ⟨146, true, (120803/500000)⟩⟩, ⟨.polynomial 98, [20, 76, 41, 92, 46, 80, 70], ⟨578, true, (151149/1000000)⟩⟩, ⟨.polynomial 78, [15, 83, 56, 31, 85, 8, 60], ⟨689, true, (211099/1000000)⟩⟩, ⟨.polynomial 32, [96, 10, 21, 53, 40, 78, 65], ⟨79, true, (184201/1000000)⟩⟩, ⟨.polynomial 33, [24, 77, 58, 79, 18, 11, 64], ⟨379, true, (68577/500000)⟩⟩, ⟨.polynomial 104, [49, 2, 90, 45, 91, 44, 68], ⟨456, true, (39351/250000)⟩⟩, ⟨.polynomial 99, [9, 98, 92], ⟨24, true, (314591/1000000)⟩⟩]
def state76 : List Endpoint := [⟨24, true, (314591/1000000)⟩, ⟨456, true, (39351/250000)⟩, ⟨379, true, (68577/500000)⟩, ⟨79, true, (184201/1000000)⟩, ⟨689, true, (211099/1000000)⟩, ⟨578, true, (151149/1000000)⟩, ⟨146, true, (120803/500000)⟩, ⟨346, true, (34359/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨24, true, (314591/1000000)⟩, ⟨456, true, (39351/250000)⟩, ⟨379, true, (68577/500000)⟩, ⟨79, true, (184201/1000000)⟩, ⟨578, true, (151149/1000000)⟩, ⟨146, true, (120803/500000)⟩, ⟨346, true, (34359/200000)⟩, ⟨268, true, (130387/1000000)⟩, ⟨69, true, (39249/125000)⟩, ⟨26, true, (128591/1000000)⟩, ⟨126, true, (42037/200000)⟩, ⟨47, true, (235119/1000000)⟩, ⟨169, true, (172819/1000000)⟩, ⟨179, true, (52439/500000)⟩, ⟨478, true, (36493/200000)⟩, ⟨279, true, (18763/100000)⟩, ⟨17, true, (218763/1000000)⟩, ⟨16, true, (214191/1000000)⟩, ⟨357, true, (194663/1000000)⟩, ⟨36, true, (155947/1000000)⟩, ⟨237, true, (349111/1000000)⟩, ⟨48, true, (181497/500000)⟩, ⟨135, true, (720523/1000000)⟩, ⟨249, true, (727519/1000000)⟩, ⟨137, true, (233/625)⟩, ⟨378, true, (33283/200000)⟩, ⟨78, true, (211279/500000)⟩, ⟨67, true, (32709/200000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨78, false, (713763/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (16638914123/25000000000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨249, false, (875437/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨18, false, (149321/200000)⟩, ⟨59, false, (32176712457/50000000000)⟩, ⟨15, false, (128579267853/200000000000)⟩, ⟨39, false, (403127380949/500000000000)⟩, ⟨34, false, (741203523957/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (625161/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 27, 28, 29, 31, 32, 33, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 79, [19, 61, 6], ⟨34, true, (210371/500000)⟩⟩, ⟨.polynomial 35, [12, 4, 49], ⟨49, true, (1601/3125)⟩⟩, ⟨.polynomial 36, [62, 18, 49], ⟨15, true, (404763/1000000)⟩⟩, ⟨.polynomial 83, [60, 59, 4], ⟨245, true, (85851/250000)⟩⟩, ⟨.polynomial 105, [10, 57, 9], ⟨134, true, (506401/1000000)⟩⟩, ⟨.polynomial 42, [58, 57, 17], ⟨139, true, (358819/1000000)⟩⟩, ⟨.polynomial 44, [20, 54, 50], ⟨489, true, (73693/200000)⟩⟩, ⟨.polynomial 48, [4], ⟨13, true, (404763/1000000)⟩⟩]
def state77 : List Endpoint := [⟨13, true, (404763/1000000)⟩, ⟨489, true, (73693/200000)⟩, ⟨139, true, (358819/1000000)⟩, ⟨134, true, (506401/1000000)⟩, ⟨245, true, (85851/250000)⟩, ⟨15, true, (404763/1000000)⟩, ⟨49, true, (1601/3125)⟩, ⟨34, true, (210371/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 49, [3], ⟨145, false, (493599/1000000)⟩⟩, ⟨.polynomial 50, [31], ⟨345, false, (279477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 16, 71, 29, 70, 28, 60], ⟨567, true, (21151/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [53, 63, 19, 30, 32, 65, 4], ⟨468, true, (11089/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [54, 64, 20, 31, 38, 37, 56], ⟨678, true, (31921/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [54, 60, 29, 73, 22, 69, 23], ⟨267, true, (1151/10000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [54, 60, 17, 74, 14, 10, 37], ⟨247, true, (23907/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [54, 60, 74, 32, 18, 28, 59], ⟨679, true, (105839/1000000)⟩⟩]
def state78 : List Endpoint := [⟨679, true, (105839/1000000)⟩, ⟨247, true, (23907/62500)⟩, ⟨267, true, (1151/10000)⟩, ⟨678, true, (31921/200000)⟩, ⟨468, true, (11089/62500)⟩, ⟨567, true, (21151/200000)⟩, ⟨345, false, (279477/1000000)⟩, ⟨145, false, (493599/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 3, 75, 43, 79, 36, 74], ⟨236, true, (12637/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [54, 65, 32, 2, 54], ⟨279, false, (15997/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [54, 65, 42, 36, 10, 15], ⟨17, true, (27369/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [55, 66, 43, 37, 9, 51], ⟨347, false, (451979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [11, 67, 69, 70, 19, 82, 12], ⟨37, true, (449299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 65, 69, 35, 27, 50, 73], ⟨367, true, (54013/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 66, 68, 26, 44, 50, 16], ⟨137, true, (373041/1000000)⟩⟩, ⟨.polynomial 52, [9, 7], ⟨249, true, (727789/1000000)⟩⟩]
def state79 : List Endpoint := [⟨249, true, (727789/1000000)⟩, ⟨137, true, (373041/1000000)⟩, ⟨367, true, (54013/500000)⟩, ⟨37, true, (449299/1000000)⟩, ⟨347, false, (451979/1000000)⟩, ⟨17, true, (27369/125000)⟩, ⟨279, false, (15997/40000)⟩, ⟨236, true, (12637/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨249, true, (727789/1000000)⟩, ⟨137, true, (373041/1000000)⟩, ⟨367, true, (54013/500000)⟩, ⟨37, true, (449299/1000000)⟩, ⟨347, false, (451979/1000000)⟩, ⟨17, true, (27369/125000)⟩, ⟨279, false, (15997/40000)⟩, ⟨236, true, (12637/100000)⟩, ⟨247, true, (23907/62500)⟩, ⟨267, true, (1151/10000)⟩, ⟨678, true, (31921/200000)⟩, ⟨468, true, (11089/62500)⟩, ⟨567, true, (21151/200000)⟩, ⟨345, false, (279477/1000000)⟩, ⟨13, true, (404763/1000000)⟩, ⟨489, true, (73693/200000)⟩, ⟨49, true, (1601/3125)⟩, ⟨379, true, (68577/500000)⟩, ⟨268, true, (130387/1000000)⟩, ⟨138, true, (301457/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨137, false, (547179/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (50527954061/62500000000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨135, false, (861093/1000000)⟩, ⟨89, false, (436869/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (138907/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 22, 26, 31, 52, 53, 55, 56, 58, 59, 60, 62, 68, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 53, [2, 12], ⟨135, true, (720631/1000000)⟩⟩, ⟨.polynomial 55, [41, 39, 12], ⟨48, true, (11357/31250)⟩⟩, ⟨.polynomial 56, [41, 7, 30], ⟨15, true, (50619/125000)⟩⟩, ⟨.polynomial 86, [10, 12, 5], ⟨237, true, (43687/125000)⟩⟩, ⟨.polynomial 92, [13, 22, 14], ⟨278, true, (101273/250000)⟩⟩, ⟨.polynomial 93, [19, 7, 8, 38, 26], ⟨36, true, (156273/1000000)⟩⟩, ⟨.polynomial 7, [41, 25, 40, 5, 28], ⟨358, true, (15103/100000)⟩⟩, ⟨.polynomial 106, [20, 30, 0, 38, 6], ⟨458, false, (127531/500000)⟩⟩]
def state80 : List Endpoint := [⟨458, false, (127531/500000)⟩, ⟨358, true, (15103/100000)⟩, ⟨36, true, (156273/1000000)⟩, ⟨278, true, (101273/250000)⟩, ⟨237, true, (43687/125000)⟩, ⟨15, true, (50619/125000)⟩, ⟨48, true, (11357/31250)⟩, ⟨135, true, (720631/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 15, [22, 36, 5, 9, 33], ⟨17, true, (219147/1000000)⟩⟩, ⟨.polynomial 94, [5, 38, 17, 26, 13], ⟨279, true, (187987/1000000)⟩⟩, ⟨.polynomial 95, [18, 37, 5, 39, 16], ⟨478, true, (11447/62500)⟩⟩, ⟨.polynomial 89, [12, 40, 28, 41, 15], ⟨179, true, (52489/500000)⟩⟩, ⟨.polynomial 101, [10, 44, 27, 6, 28, 32, 38], ⟨346, true, (172283/1000000)⟩⟩, ⟨.polynomial 36, [52, 4, 41], ⟨15, true, (405147/1000000)⟩⟩, ⟨.polynomial 91, [44, 43, 2], ⟨149, true, (145489/500000)⟩⟩, ⟨.polynomial 44, [4, 44, 42], ⟨489, true, (5768/15625)⟩⟩]
def state81 : List Endpoint := [⟨489, true, (5768/15625)⟩, ⟨149, true, (145489/500000)⟩, ⟨15, true, (405147/1000000)⟩, ⟨346, true, (172283/1000000)⟩, ⟨179, true, (52489/500000)⟩, ⟨478, true, (11447/62500)⟩, ⟨279, true, (187987/1000000)⟩, ⟨17, true, (219147/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨489, true, (5768/15625)⟩, ⟨149, true, (145489/500000)⟩, ⟨15, true, (405147/1000000)⟩, ⟨346, true, (172283/1000000)⟩, ⟨478, true, (11447/62500)⟩, ⟨279, true, (187987/1000000)⟩, ⟨458, false, (127531/500000)⟩, ⟨48, true, (11357/31250)⟩, ⟨135, true, (720631/1000000)⟩, ⟨249, true, (727789/1000000)⟩, ⟨368, true, (115457/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (78332817821/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 5, 6, 8, 14, 15, 16, 36, 38, 40, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 48, [2], ⟨13, true, (405147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [13, 14, 16, 5, 4, 11, 19], ⟨367, true, (54049/500000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (54049/500000)⟩, ⟨13, true, (405147/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-405147/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-11357/31250),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-727789/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-720631/1000000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-5768/15625),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-145489/500000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-54049/500000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-187987/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[10]), ((-418969/500000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (405147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((405147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (11357/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((11357/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (727789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((727789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨135, true, (720631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((720631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (5768/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((5768/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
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
  · have he := hb (⟨149, true, (145489/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((145489/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := hb (⟨367, true, (54049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((54049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (187987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((187987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (127531/500000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((127531/500000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126323/1000000),(25073/62500)), ((4991/40000),(582613/2000000)), ((9779/15625),(860967/1000000)), ((489737/1000000),(497/625)), ((9779/15625),(860967/1000000)), ((119379/200000),(871663/1000000)), ((77741/200000),(643727/1000000)), ((219323/1000000),(749529/2000000)), ((312747/1000000),(611431/1000000)), ((624367/1000000),(427399/500000)), ((418969/500000),1), ((126323/1000000),(8227/20000)), ((4991/40000),(425843/1000000)), ((2632/3125),1)]

def box0 : Box := [((63131/500000),(100591/250000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((244843/500000),(79549/100000)), ((15643/25000),(861093/1000000)), ((119353/200000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((109631/500000),(749529/2000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((400751/500000),1), ((63131/500000),(52523/125000)), ((124563/1000000),(426079/1000000)), ((42073/50000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(100591/250000)⟩, ⟨0,5,true,(119353/200000)⟩, ⟨1,3,true,(244843/500000)⟩, ⟨2,12,false,(426079/1000000)⟩, ⟨3,10,true,(400751/500000)⟩, ⟨4,3,false,(79549/100000)⟩, ⟨5,4,true,(15643/25000)⟩, ⟨6,11,false,(52523/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63131/500000),(100591/250000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((244843/500000),(795313/1000000)), ((15643/25000),(861093/1000000)), ((119353/200000),(435929/500000)), ((97101/250000),(670767/1000000)), ((109631/500000),(749529/2000000)), ((6251/20000),(611997/1000000)), ((78029/125000),(854929/1000000)), ((400751/500000),1), ((63131/500000),(52523/125000)), ((124563/1000000),(426079/1000000)), ((421059/500000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(795313/1000000)⟩, ⟨8,5,false,(435929/500000)⟩, ⟨8,13,true,(421059/500000)⟩, ⟨9,6,true,(97101/250000)⟩, ⟨10,9,false,(854929/1000000)⟩, ⟨11,6,false,(670767/1000000)⟩, ⟨12,8,true,(6251/20000)⟩, ⟨13,9,true,(78029/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63131/500000),(100591/250000)), ((31183/250000),(582613/2000000)), ((15643/25000),(430499/500000)), ((244843/500000),(795313/1000000)), ((15643/25000),(430499/500000)), ((119353/200000),(435929/500000)), ((97101/250000),(160941/250000)), ((109631/500000),(749529/2000000)), ((6251/20000),(611683/1000000)), ((78029/125000),(854929/1000000)), ((418969/500000),1), ((63131/500000),(52523/125000)), ((31183/250000),(426079/1000000)), ((421059/500000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(611683/1000000)⟩, ⟨15,6,false,(160941/250000)⟩, ⟨16,2,true,(15643/25000)⟩, ⟨17,10,true,(418969/500000)⟩, ⟨18,2,false,(430499/500000)⟩, ⟨19,4,false,(430499/500000)⟩, ⟨20,12,true,(31183/250000)⟩, ⟨21,1,true,(31183/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126313/1000000),(401303/1000000)), ((31183/250000),(582613/2000000)), ((15643/25000),(860987/1000000)), ((244843/500000),(795251/1000000)), ((78229/125000),(430499/500000)), ((149217/250000),(435929/500000)), ((97101/250000),(160941/250000)), ((109631/500000),(749529/2000000)), ((6251/20000),(611683/1000000)), ((78029/125000),(854929/1000000)), ((418969/500000),1), ((126313/1000000),(52523/125000)), ((31183/250000),(425903/1000000)), ((421059/500000),1)]
def cutGroup3 : List Cut := [⟨22,0,true,(126313/1000000)⟩, ⟨0,0,false,(401303/1000000)⟩, ⟨0,5,true,(149217/250000)⟩, ⟨23,11,true,(126313/1000000)⟩, ⟨2,12,false,(425903/1000000)⟩, ⟨3,2,false,(860987/1000000)⟩, ⟨4,3,false,(795251/1000000)⟩, ⟨5,4,true,(78229/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126313/1000000),(401303/1000000)), ((31183/250000),(582613/2000000)), ((15643/25000),(860987/1000000)), ((244843/500000),(49701/62500)), ((78229/125000),(430499/500000)), ((149217/250000),(43587/50000)), ((388653/1000000),(160941/250000)), ((109631/500000),(749529/2000000)), ((312719/1000000),(611683/1000000)), ((312153/500000),(854847/1000000)), ((418969/500000),1), ((126313/1000000),(411403/1000000)), ((31183/250000),(425903/1000000)), ((210549/250000),1)]
def cutGroup4 : List Cut := [⟨6,11,false,(411403/1000000)⟩, ⟨7,3,false,(49701/62500)⟩, ⟨8,5,false,(43587/50000)⟩, ⟨8,13,true,(210549/250000)⟩, ⟨9,6,true,(388653/1000000)⟩, ⟨10,9,false,(854847/1000000)⟩, ⟨12,8,true,(312719/1000000)⟩, ⟨13,9,true,(312153/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126313/1000000),(401303/1000000)), ((3119/25000),(582613/2000000)), ((78229/125000),(860967/1000000)), ((244843/500000),(49701/62500)), ((78229/125000),(860967/1000000)), ((149217/250000),(43587/50000)), ((388653/1000000),(160941/250000)), ((219313/1000000),(749529/2000000)), ((312719/1000000),(152877/250000)), ((312153/500000),(854847/1000000)), ((418969/500000),1), ((126313/1000000),(411403/1000000)), ((3119/25000),(425903/1000000)), ((210549/250000),1)]
def cutGroup5 : List Cut := [⟨14,8,false,(152877/250000)⟩, ⟨24,7,true,(219313/1000000)⟩, ⟨16,2,true,(78229/125000)⟩, ⟨16,4,false,(860987/1000000)⟩, ⟨18,2,false,(860967/1000000)⟩, ⟨19,4,false,(860967/1000000)⟩, ⟨20,12,true,(3119/25000)⟩, ⟨21,1,true,(3119/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126323/1000000),(25073/62500)), ((3119/25000),(582613/2000000)), ((78229/125000),(860967/1000000)), ((489737/1000000),(497/625)), ((9779/15625),(860967/1000000)), ((119379/200000),(43587/50000)), ((388653/1000000),(160941/250000)), ((219313/1000000),(749529/2000000)), ((312719/1000000),(152877/250000)), ((312153/500000),(854847/1000000)), ((418969/500000),1), ((126323/1000000),(411403/1000000)), ((3119/25000),(425843/1000000)), ((210549/250000),1)]
def cutGroup6 : List Cut := [⟨22,0,true,(126323/1000000)⟩, ⟨0,0,false,(25073/62500)⟩, ⟨0,5,true,(119379/200000)⟩, ⟨1,3,true,(489737/1000000)⟩, ⟨23,11,true,(126323/1000000)⟩, ⟨2,12,false,(425843/1000000)⟩, ⟨4,3,false,(497/625)⟩, ⟨5,4,true,(9779/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126323/1000000),(25073/62500)), ((3119/25000),(582613/2000000)), ((78229/125000),(860967/1000000)), ((489737/1000000),(497/625)), ((9779/15625),(860967/1000000)), ((119379/200000),(871663/1000000)), ((77741/200000),(160941/250000)), ((219313/1000000),(749529/2000000)), ((312747/1000000),(611431/1000000)), ((624367/1000000),(427399/500000)), ((418969/500000),1), ((126323/1000000),(8227/20000)), ((3119/25000),(425843/1000000)), ((2632/3125),1)]
def cutGroup7 : List Cut := [⟨6,11,false,(8227/20000)⟩, ⟨8,5,false,(871663/1000000)⟩, ⟨8,13,true,(2632/3125)⟩, ⟨9,6,true,(77741/200000)⟩, ⟨10,9,false,(427399/500000)⟩, ⟨12,8,true,(312747/1000000)⟩, ⟨13,9,true,(624367/1000000)⟩, ⟨14,8,false,(611431/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨24,7,true,(219323/1000000)⟩, ⟨15,6,false,(643727/1000000)⟩, ⟨16,2,true,(9779/15625)⟩, ⟨20,12,true,(4991/40000)⟩, ⟨21,1,true,(4991/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((25061467/40000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3314431523/12500000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1107773737/62500000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-344966887601/2000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-9040066661/50000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((43157542713/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1275782051/8000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-122026893157/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-38020987873/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((57057856551/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-419230913371/2000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-383199134003/2000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-109900115367/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-19643003407/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((15256131591/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨359, false, (11503/15625)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨134, false, (6436001349/7812500000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨245, false, (629827094303/1000000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨235, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨58, false, (873677/1000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨48, false, (668877/1000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨25, false, (64979507933/125000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (197814051017/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (262838238543/2000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (209014629143/1000000000000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨289, true, (81010665057/200000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (200381279351/2000000000000)⟩, ⟨128, true, (5673130003/15625000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84773548699/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (327682536963/2000000000000)⟩, ⟨69, true, (344966887601/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (486688316917/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16223965691/62500000000)⟩, ⟨38, true, (99521436469/1000000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨34, true, (5527622381/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (2598155719/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((2598155719/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (202062990781/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((202062990781/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (24744326797/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((24744326797/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (224368742097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((224368742097/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (247682250893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((247682250893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (30062183001/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((30062183001/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (11503/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((11503/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (860967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((860967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (482877257/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((482877257/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (6436001349/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((6436001349/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (35009/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((35009/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (32569097817/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((32569097817/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (35009/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((35009/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34484893167/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34484893167/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (629827094303/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((629827094303/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (11503/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((11503/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (11503/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((11503/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873677/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873677/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (37267/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((37267/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (10049906531/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((10049906531/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (873677/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((873677/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32085657189/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32085657189/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16566640363/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16566640363/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (668877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((668877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (201500207737/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((201500207737/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (860967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((860967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (46276034309/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((46276034309/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (21712238671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((21712238671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (64979507933/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((64979507933/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (64494010351/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((64494010351/125000000000))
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
    floor_seed hs (5,1,8) true (197814051017/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-197814051017/500000000000))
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
    floor_seed hs (4,5,6) true (262838238543/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-262838238543/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,7) true (209014629143/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-209014629143/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (252317749107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-252317749107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (139033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-139033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (81010665057/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-81010665057/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (200381279351/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-200381279351/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (5673130003/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-5673130003/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84773548699/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84773548699/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (565679178073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-565679178073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (327682536963/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-327682536963/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (344966887601/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-344966887601/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (486688316917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-486688316917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (16223965691/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-16223965691/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (99521436469/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-99521436469/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (9779/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9779/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5527622381/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5527622381/15625000000))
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 78, 50], ⟨39, true, (358483/1000000)⟩⟩, ⟨.polynomial 1, [74, 70, 48], ⟨245, true, (317419/1000000)⟩⟩, ⟨.polynomial 2, [61, 51, 43], ⟨349, true, (197507/500000)⟩⟩, ⟨.polynomial 3, [97, 86, 95, 92, 31], ⟨13, true, (161881/1000000)⟩⟩, ⟨.polynomial 4, [97, 70, 96, 75, 17], ⟨29, true, (107287/1000000)⟩⟩, ⟨.polynomial 5, [79, 74, 78, 75, 19], ⟨126, true, (36529/250000)⟩⟩, ⟨.polynomial 6, [79, 74, 77, 75, 20], ⟨269, true, (17959/125000)⟩⟩, ⟨.polynomial 7, [68, 60, 65, 64, 16], ⟨358, true, (15679/125000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (15679/125000)⟩, ⟨269, true, (17959/125000)⟩, ⟨126, true, (36529/250000)⟩, ⟨29, true, (107287/1000000)⟩, ⟨13, true, (161881/1000000)⟩, ⟨349, true, (197507/500000)⟩, ⟨245, true, (317419/1000000)⟩, ⟨39, true, (358483/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 58, 5, 63, 13], ⟨346, true, (139157/1000000)⟩⟩, ⟨.polynomial 9, [67, 61, 6, 62, 18], ⟨389, true, (41319/250000)⟩⟩, ⟨.polynomial 10, [67, 60, 66, 65, 15], ⟨356, true, (150503/1000000)⟩⟩, ⟨.polynomial 11, [88, 51, 82, 69, 19], ⟨248, true, (8919/62500)⟩⟩, ⟨.polynomial 12, [86, 52, 0, 54, 24], ⟨148, true, (112907/500000)⟩⟩, ⟨.polynomial 13, [102, 52, 95, 70, 34], ⟨357, true, (191279/1000000)⟩⟩, ⟨.polynomial 14, [96, 52, 95, 53, 35], ⟨578, true, (127869/1000000)⟩⟩, ⟨.polynomial 15, [11, 54, 98, 69, 22], ⟨17, true, (107897/1000000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (107897/1000000)⟩, ⟨578, true, (127869/1000000)⟩, ⟨357, true, (191279/1000000)⟩, ⟨148, true, (112907/500000)⟩, ⟨248, true, (8919/62500)⟩, ⟨356, true, (150503/1000000)⟩, ⟨389, true, (41319/250000)⟩, ⟨346, true, (139157/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 58, 96, 87, 38], ⟨129, true, (57027/500000)⟩⟩, ⟨.polynomial 17, [88, 47, 79, 58, 19], ⟨279, true, (41307/250000)⟩⟩, ⟨.polynomial 18, [48, 103, 58, 100, 59, 99, 37], ⟨478, true, (37061/250000)⟩⟩, ⟨.polynomial 19, [80, 3, 67, 106, 79, 101, 26], ⟨47, true, (20293/125000)⟩⟩, ⟨.polynomial 20, [75, 88, 70, 90, 72, 89, 36], ⟨169, true, (24807/200000)⟩⟩, ⟨.polynomial 21, [64, 11, 53, 79, 62, 74, 24], ⟨378, true, (111349/1000000)⟩⟩, ⟨.polynomial 22, [105, 71, 61, 21, 104, 74, 28], ⟨17, true, (4631/40000)⟩⟩, ⟨.polynomial 23, [96, 72, 88, 20, 95, 73, 38], ⟨467, true, (96893/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (96893/1000000)⟩, ⟨17, true, (4631/40000)⟩, ⟨378, true, (111349/1000000)⟩, ⟨169, true, (24807/200000)⟩, ⟨47, true, (20293/125000)⟩, ⟨478, true, (37061/250000)⟩, ⟨279, true, (41307/250000)⟩, ⟨129, true, (57027/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [113, 66, 107, 21, 20, 68, 31], ⟨49, true, (348303/1000000)⟩⟩, ⟨.polynomial 25, [3, 62, 55, 82, 15, 64, 26], ⟨379, true, (111683/1000000)⟩⟩, ⟨.polynomial 26, [119, 61, 1, 95, 21, 73, 38], ⟨56, true, (71029/500000)⟩⟩, ⟨.polynomial 27, [120, 61, 98, 109, 22, 73, 49], ⟨257, true, (121287/1000000)⟩⟩, ⟨.polynomial 28, [102, 59, 70, 93, 11, 4, 40], ⟨167, true, (5119/50000)⟩⟩, ⟨.polynomial 29, [90, 0, 77, 80, 89, 65, 36], ⟨467, true, (101179/1000000)⟩⟩, ⟨.polynomial 30, [119, 62, 113, 4, 26, 64, 37], ⟨79, true, (121281/1000000)⟩⟩, ⟨.polynomial 31, [88, 61, 84, 65, 23, 63, 32], ⟨379, true, (126389/1000000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (126389/1000000)⟩, ⟨79, true, (121281/1000000)⟩, ⟨467, true, (101179/1000000)⟩, ⟨167, true, (5119/50000)⟩, ⟨257, true, (121287/1000000)⟩, ⟨56, true, (71029/500000)⟩, ⟨379, true, (111683/1000000)⟩, ⟨49, true, (348303/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨379, true, (126389/1000000)⟩, ⟨79, true, (121281/1000000)⟩, ⟨467, true, (101179/1000000)⟩, ⟨257, true, (121287/1000000)⟩, ⟨56, true, (71029/500000)⟩, ⟨17, true, (4631/40000)⟩, ⟨169, true, (24807/200000)⟩, ⟨47, true, (20293/125000)⟩, ⟨478, true, (37061/250000)⟩, ⟨279, true, (41307/250000)⟩, ⟨129, true, (57027/500000)⟩, ⟨578, true, (127869/1000000)⟩, ⟨357, true, (191279/1000000)⟩, ⟨148, true, (112907/500000)⟩, ⟨356, true, (150503/1000000)⟩, ⟨346, true, (139157/1000000)⟩, ⟨358, true, (15679/125000)⟩, ⟨269, true, (17959/125000)⟩, ⟨126, true, (36529/250000)⟩, ⟨29, true, (107287/1000000)⟩, ⟨245, true, (317419/1000000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨359, false, (11503/15625)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨245, false, (629827094303/1000000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨235, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨58, false, (873677/1000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨48, false, (668877/1000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨289, true, (81010665057/200000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (5673130003/15625000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (327682536963/2000000000000)⟩, ⟨69, true, (344966887601/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (486688316917/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16223965691/62500000000)⟩, ⟨38, true, (99521436469/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨34, true, (5527622381/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 71, 73, 74, 75, 76, 77, 78, 80, 82, 85, 87, 89, 90, 92, 93, 94, 95, 96, 99, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 1, 55], ⟨49, true, (3013/8000)⟩⟩, ⟨.polynomial 33, [85, 6, 55], ⟨15, true, (12071/40000)⟩⟩, ⟨.polynomial 34, [86, 3, 55], ⟨59, true, (307281/1000000)⟩⟩, ⟨.polynomial 35, [81, 76, 17], ⟨235, true, (336503/1000000)⟩⟩, ⟨.polynomial 36, [7, 13, 57], ⟨259, true, (75903/200000)⟩⟩, ⟨.polynomial 37, [33, 19, 69], ⟨156, false, (77183/125000)⟩⟩, ⟨.polynomial 38, [18, 6, 59], ⟨359, true, (102667/250000)⟩⟩, ⟨.polynomial 39, [71, 69, 13], ⟨139, true, (62007/200000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (62007/200000)⟩, ⟨359, true, (102667/250000)⟩, ⟨156, false, (77183/125000)⟩, ⟨259, true, (75903/200000)⟩, ⟨235, true, (336503/1000000)⟩, ⟨59, true, (307281/1000000)⟩, ⟨15, true, (12071/40000)⟩, ⟨49, true, (3013/8000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 63, 58], ⟨469, true, (287179/1000000)⟩⟩, ⟨.polynomial 41, [17, 64, 58], ⟨489, true, (83561/250000)⟩⟩, ⟨.polynomial 42, [21, 63, 59], ⟨589, true, (313869/1000000)⟩⟩, ⟨.polynomial 43, [9, 5], ⟨16, true, (119629/1000000)⟩⟩, ⟨.polynomial 44, [3, 36], ⟨146, true, (20151/125000)⟩⟩, ⟨.polynomial 45, [11], ⟨13, true, (12071/40000)⟩⟩, ⟨.polynomial 46, [75], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 47, [80], ⟨345, false, (153/500)⟩⟩]
def state5 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (12071/40000)⟩, ⟨146, true, (20151/125000)⟩, ⟨16, true, (119629/1000000)⟩, ⟨589, true, (313869/1000000)⟩, ⟨489, true, (83561/250000)⟩, ⟨469, true, (287179/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 31, 101, 104, 14, 81, 77], ⟨156, true, (167703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 32, 102, 105, 101, 29, 77], ⟨567, true, (1646/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [64, 33, 103, 106, 100, 10, 74], ⟨169, true, (143623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [63, 81, 99, 107, 102, 35, 8], ⟨568, true, (94429/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [61, 74, 25, 104, 111, 93, 38], ⟨267, true, (100697/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 75, 26, 105, 111, 89, 88], ⟨347, true, (111569/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [63, 76, 27, 106, 109, 38, 85], ⟨378, true, (65103/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 3, 104, 27, 117, 19, 100], ⟨236, true, (2973/25000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (2973/25000)⟩, ⟨378, true, (65103/500000)⟩, ⟨347, true, (111569/500000)⟩, ⟨267, true, (100697/1000000)⟩, ⟨568, true, (94429/500000)⟩, ⟨169, true, (143623/1000000)⟩, ⟨567, true, (1646/15625)⟩, ⟨156, true, (167703/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [62, 76, 105, 12, 110, 85, 83], ⟨456, true, (136993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 39, 98, 1, 117, 11, 23], ⟨16, true, (153097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [61, 88, 43, 2, 96, 3, 75], ⟨678, true, (123757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [61, 2, 100, 102, 46, 26, 24], ⟨69, true, (44147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 15, 46, 103, 105, 94, 91], ⟨368, true, (14133/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 81, 100, 47, 49, 90, 88], ⟨456, true, (139877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [61, 82, 101, 48, 104, 86, 20], ⟨469, true, (168157/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [62, 83, 102, 49, 40, 82, 80], ⟨679, true, (101249/1000000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (101249/1000000)⟩, ⟨469, true, (168157/500000)⟩, ⟨456, true, (139877/1000000)⟩, ⟨368, true, (14133/125000)⟩, ⟨69, true, (44147/250000)⟩, ⟨678, true, (123757/1000000)⟩, ⟨16, true, (153097/1000000)⟩, ⟨456, true, (136993/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨679, true, (101249/1000000)⟩, ⟨469, true, (168157/500000)⟩, ⟨456, true, (139877/1000000)⟩, ⟨368, true, (14133/125000)⟩, ⟨69, true, (44147/250000)⟩, ⟨678, true, (123757/1000000)⟩, ⟨16, true, (153097/1000000)⟩, ⟨236, true, (2973/25000)⟩, ⟨347, true, (111569/500000)⟩, ⟨267, true, (100697/1000000)⟩, ⟨169, true, (143623/1000000)⟩, ⟨567, true, (1646/15625)⟩, ⟨156, true, (167703/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (12071/40000)⟩, ⟨146, true, (20151/125000)⟩, ⟨489, true, (83561/250000)⟩, ⟨139, true, (62007/200000)⟩, ⟨359, true, (102667/250000)⟩, ⟨259, true, (75903/200000)⟩, ⟨15, true, (12071/40000)⟩, ⟨379, true, (126389/1000000)⟩, ⟨257, true, (121287/1000000)⟩, ⟨129, true, (57027/500000)⟩, ⟨578, true, (127869/1000000)⟩, ⟨357, true, (191279/1000000)⟩, ⟨148, true, (112907/500000)⟩, ⟨346, true, (139157/1000000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨359, false, (11503/15625)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨235, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨58, false, (873677/1000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨48, false, (668877/1000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨289, true, (81010665057/200000000000)⟩, ⟨128, true, (5673130003/15625000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (327682536963/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (486688316917/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16223965691/62500000000)⟩, ⟨35, true, (9779/15625)⟩, ⟨34, true, (5527622381/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 27, 30, 32, 35, 42, 43, 44, 45, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 121, 122, 124, 125, 126] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 16, 70, 28, 93, 92, 91], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 60, 23, 27, 16, 22, 85], ⟨17, true, (9701/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [37, 61, 24, 28, 74, 67, 19], ⟨478, true, (973/6250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 13, 71, 73, 74, 22], ⟨356, true, (170869/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [38, 14, 72, 74, 76, 31, 21], ⟨468, true, (150859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 65, 68, 71, 95, 94, 20], ⟨37, true, (372379/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 63, 67, 69, 93, 12, 10], ⟨67, true, (61389/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [39, 64, 68, 70, 21, 41], ⟨137, false, (109351/200000)⟩⟩]
def state8 : List Endpoint := [⟨137, false, (109351/200000)⟩, ⟨67, true, (61389/500000)⟩, ⟨37, true, (372379/1000000)⟩, ⟨468, true, (150859/1000000)⟩, ⟨356, true, (170869/1000000)⟩, ⟨478, true, (973/6250)⟩, ⟨17, true, (9701/62500)⟩, ⟨26, true, (116991/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [39, 64, 69, 5, 58, 52], ⟨78, false, (355771/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [40, 65, 70, 6, 89, 85, 33], ⟨127, true, (54847/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 66, 69, 35, 81, 79, 28], ⟨137, true, (21437/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 67, 70, 36, 7, 14, 79], ⟨367, true, (106693/1000000)⟩⟩, ⟨.polynomial 48, [90, 67], ⟨49, true, (104133/250000)⟩⟩, ⟨.polynomial 49, [22, 13], ⟨249, true, (177199/250000)⟩⟩, ⟨.polynomial 50, [2, 25], ⟨135, true, (718887/1000000)⟩⟩, ⟨.polynomial 51, [14, 102, 94], ⟨24, true, (302991/1000000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (302991/1000000)⟩, ⟨135, true, (718887/1000000)⟩, ⟨249, true, (177199/250000)⟩, ⟨49, true, (104133/250000)⟩, ⟨367, true, (106693/1000000)⟩, ⟨137, true, (21437/62500)⟩, ⟨127, true, (54847/250000)⟩, ⟨78, false, (355771/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [103, 99, 11], ⟨48, true, (336859/1000000)⟩⟩, ⟨.polynomial 53, [103, 15, 77], ⟨15, true, (10663/31250)⟩⟩, ⟨.polynomial 54, [11, 101, 23], ⟨78, true, (67907/200000)⟩⟩, ⟨.polynomial 55, [26, 96, 15], ⟨235, true, (382789/1000000)⟩⟩, ⟨.polynomial 1, [99, 97, 22], ⟨245, true, (325877/1000000)⟩⟩, ⟨.polynomial 56, [44, 11, 81], ⟨125, true, (17347/40000)⟩⟩, ⟨.polynomial 2, [30, 44, 83], ⟨349, true, (442527/1000000)⟩⟩, ⟨.polynomial 57, [93, 26, 81], ⟨138, true, (37383/125000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (37383/125000)⟩, ⟨349, true, (442527/1000000)⟩, ⟨125, true, (17347/40000)⟩, ⟨245, true, (325877/1000000)⟩, ⟨235, true, (382789/1000000)⟩, ⟨78, true, (67907/200000)⟩, ⟨15, true, (10663/31250)⟩, ⟨48, true, (336859/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [94, 92, 34], ⟨139, true, (329623/1000000)⟩⟩, ⟨.polynomial 59, [22, 86, 81], ⟨489, true, (4271/12500)⟩⟩, ⟨.polynomial 60, [119, 11, 41, 6, 78], ⟨123, true, (211823/1000000)⟩⟩, ⟨.polynomial 61, [116, 97, 42, 23, 63], ⟨36, true, (63747/500000)⟩⟩, ⟨.polynomial 7, [102, 4, 100, 13, 42], ⟨358, true, (150397/1000000)⟩⟩, ⟨.polynomial 9, [101, 4, 6, 5, 43], ⟨389, true, (226073/1000000)⟩⟩, ⟨.polynomial 10, [15, 98, 49, 100, 64], ⟨356, true, (87359/500000)⟩⟩, ⟨.polynomial 11, [113, 5, 17, 103, 68], ⟨248, true, (157777/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (157777/1000000)⟩, ⟨356, true, (87359/500000)⟩, ⟨389, true, (226073/1000000)⟩, ⟨358, true, (150397/1000000)⟩, ⟨36, true, (63747/500000)⟩, ⟨123, true, (211823/1000000)⟩, ⟨489, true, (4271/12500)⟩, ⟨139, true, (329623/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨248, true, (157777/1000000)⟩, ⟨356, true, (87359/500000)⟩, ⟨389, true, (226073/1000000)⟩, ⟨358, true, (150397/1000000)⟩, ⟨36, true, (63747/500000)⟩, ⟨123, true, (211823/1000000)⟩, ⟨489, true, (4271/12500)⟩, ⟨139, true, (329623/1000000)⟩, ⟨138, true, (37383/125000)⟩, ⟨349, true, (442527/1000000)⟩, ⟨125, true, (17347/40000)⟩, ⟨245, true, (325877/1000000)⟩, ⟨78, true, (67907/200000)⟩, ⟨15, true, (10663/31250)⟩, ⟨48, true, (336859/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718887/1000000)⟩, ⟨249, true, (177199/250000)⟩, ⟨49, true, (104133/250000)⟩, ⟨137, true, (21437/62500)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨37, true, (372379/1000000)⟩, ⟨468, true, (150859/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (168157/500000)⟩, ⟨456, true, (139877/1000000)⟩, ⟨368, true, (14133/125000)⟩, ⟨236, true, (2973/25000)⟩, ⟨156, true, (167703/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (12071/40000)⟩, ⟨359, true, (102667/250000)⟩, ⟨259, true, (75903/200000)⟩, ⟨379, true, (126389/1000000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨235, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨58, false, (873677/1000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨289, true, (81010665057/200000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (486688316917/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (16223965691/62500000000)⟩, ⟨35, true, (9779/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 31, 33, 34, 35, 39, 44, 45, 46, 47, 51, 52, 54, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 125] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [81, 6, 0, 67, 46], ⟨148, true, (271131/1000000)⟩⟩, ⟨.polynomial 13, [90, 66, 87, 17, 55], ⟨357, true, (97443/500000)⟩⟩, ⟨.polynomial 62, [34, 31, 15, 76, 44], ⟨16, true, (154419/1000000)⟩⟩, ⟨.polynomial 15, [35, 68, 16, 22, 45], ⟨17, true, (16853/100000)⟩⟩, ⟨.polynomial 17, [21, 65, 82, 70, 42], ⟨279, true, (167453/1000000)⟩⟩, ⟨.polynomial 18, [66, 93, 11, 91, 71, 90, 57], ⟨478, true, (157307/1000000)⟩⟩, ⟨.polynomial 19, [83, 2, 78, 28, 82, 92, 48], ⟨47, true, (40479/200000)⟩⟩, ⟨.polynomial 20, [81, 41, 80, 17, 14, 86, 56], ⟨169, true, (72183/500000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (72183/500000)⟩, ⟨47, true, (40479/200000)⟩, ⟨478, true, (157307/1000000)⟩, ⟨279, true, (167453/1000000)⟩, ⟨17, true, (16853/100000)⟩, ⟨16, true, (154419/1000000)⟩, ⟨357, true, (97443/500000)⟩, ⟨148, true, (271131/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [24, 32, 21, 36, 40, 87, 65], ⟨126, true, (177411/1000000)⟩⟩, ⟨.polynomial 64, [79, 37, 12, 89, 84, 88, 39], ⟨268, true, (22023/200000)⟩⟩, ⟨.polynomial 65, [98, 84, 36, 42, 97, 26, 41], ⟨56, true, (46189/250000)⟩⟩, ⟨.polynomial 66, [98, 18, 36, 43, 29, 85, 42], ⟨69, true, (237009/1000000)⟩⟩, ⟨.polynomial 67, [12, 19, 18, 17, 29, 20, 43], ⟨289, true, (93303/200000)⟩⟩, ⟨.polynomial 68, [13, 86, 19, 41, 30, 40, 57], ⟨346, true, (77377/500000)⟩⟩, ⟨.polynomial 69, [25, 87, 93, 23, 94, 47, 62], ⟨456, true, (148947/1000000)⟩⟩, ⟨.polynomial 70, [31, 102, 28, 1, 47, 0, 72], ⟨146, true, (191191/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (191191/1000000)⟩, ⟨456, true, (148947/1000000)⟩, ⟨346, true, (77377/500000)⟩, ⟨289, true, (93303/200000)⟩, ⟨69, true, (237009/1000000)⟩, ⟨56, true, (46189/250000)⟩, ⟨268, true, (22023/200000)⟩, ⟨126, true, (177411/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [102, 22, 28, 85, 101, 82, 71], ⟨578, true, (32781/250000)⟩⟩, ⟨.polynomial 72, [94, 80, 89, 44, 33, 40, 48], ⟨568, true, (212101/1000000)⟩⟩, ⟨.polynomial 73, [17, 91, 26, 43, 93, 10, 49], ⟨689, true, (193093/1000000)⟩⟩, ⟨.polynomial 30, [108, 81, 32, 54, 51, 83, 61], ⟨79, true, (150291/1000000)⟩⟩, ⟨.polynomial 31, [36, 81, 28, 84, 23, 82, 57], ⟨379, true, (134433/1000000)⟩⟩, ⟨.polynomial 74, [25, 108, 7], ⟨34, true, (23453/62500)⟩⟩, ⟨.polynomial 32, [15, 2, 88], ⟨49, true, (222843/500000)⟩⟩, ⟨.polynomial 33, [109, 19, 88], ⟨15, true, (35453/100000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (35453/100000)⟩, ⟨49, true, (222843/500000)⟩, ⟨34, true, (23453/62500)⟩, ⟨379, true, (134433/1000000)⟩, ⟨79, true, (150291/1000000)⟩, ⟨689, true, (193093/1000000)⟩, ⟨568, true, (212101/1000000)⟩, ⟨578, true, (32781/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [13, 107, 6], ⟨58, true, (489857/1000000)⟩⟩, ⟨.polynomial 76, [22, 108, 88], ⟨18, true, (340419/1000000)⟩⟩, ⟨.polynomial 77, [109, 14, 7], ⟨89, true, (261551/500000)⟩⟩, ⟨.polynomial 35, [55, 106, 28], ⟨235, true, (193319/500000)⟩⟩, ⟨.polynomial 78, [108, 107, 13], ⟨245, true, (334947/1000000)⟩⟩, ⟨.polynomial 38, [27, 8, 93], ⟨359, true, (422319/1000000)⟩⟩, ⟨.polynomial 39, [104, 103, 22], ⟨139, true, (165183/500000)⟩⟩, ⟨.polynomial 41, [25, 97, 92], ⟨489, true, (343307/1000000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (343307/1000000)⟩, ⟨139, true, (165183/500000)⟩, ⟨359, true, (422319/1000000)⟩, ⟨245, true, (334947/1000000)⟩, ⟨235, true, (193319/500000)⟩, ⟨89, true, (261551/500000)⟩, ⟨18, true, (340419/1000000)⟩, ⟨58, true, (489857/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨489, true, (343307/1000000)⟩, ⟨139, true, (165183/500000)⟩, ⟨359, true, (422319/1000000)⟩, ⟨245, true, (334947/1000000)⟩, ⟨235, true, (193319/500000)⟩, ⟨89, true, (261551/500000)⟩, ⟨18, true, (340419/1000000)⟩, ⟨58, true, (489857/1000000)⟩, ⟨15, true, (35453/100000)⟩, ⟨49, true, (222843/500000)⟩, ⟨34, true, (23453/62500)⟩, ⟨379, true, (134433/1000000)⟩, ⟨79, true, (150291/1000000)⟩, ⟨578, true, (32781/250000)⟩, ⟨146, true, (191191/1000000)⟩, ⟨456, true, (148947/1000000)⟩, ⟨346, true, (77377/500000)⟩, ⟨289, true, (93303/200000)⟩, ⟨69, true, (237009/1000000)⟩, ⟨56, true, (46189/250000)⟩, ⟨268, true, (22023/200000)⟩, ⟨126, true, (177411/1000000)⟩, ⟨279, true, (167453/1000000)⟩, ⟨17, true, (16853/100000)⟩, ⟨357, true, (97443/500000)⟩, ⟨389, true, (226073/1000000)⟩, ⟨358, true, (150397/1000000)⟩, ⟨36, true, (63747/500000)⟩, ⟨138, true, (37383/125000)⟩, ⟨48, true, (336859/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718887/1000000)⟩, ⟨249, true, (177199/250000)⟩, ⟨137, true, (21437/62500)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (168157/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨58, false, (873677/1000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 30, 34, 35, 36, 40, 46, 47, 48, 49, 51, 52, 53, 56, 57, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 123] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [13, 66, 63], ⟨589, true, (79281/250000)⟩⟩, ⟨.polynomial 79, [30, 63], ⟨248, true, (166963/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (35453/100000)⟩⟩, ⟨.polynomial 47, [34], ⟨345, false, (281113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [64, 20, 91, 31, 12, 35, 78], ⟨156, true, (175019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 21, 92, 32, 91, 29, 78], ⟨567, true, (105797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [66, 22, 93, 33, 91, 7, 75], ⟨169, true, (77421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [65, 82, 25, 34, 36, 84, 7], ⟨468, true, (160731/1000000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (160731/1000000)⟩, ⟨169, true, (77421/500000)⟩, ⟨567, true, (105797/1000000)⟩, ⟨156, true, (175019/500000)⟩, ⟨345, false, (281113/1000000)⟩, ⟨13, true, (35453/100000)⟩, ⟨248, true, (166963/1000000)⟩, ⟨589, true, (79281/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [66, 83, 26, 35, 15, 34, 7], ⟨568, true, (107969/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 76, 32, 95, 45, 89, 30], ⟨267, true, (10871/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 77, 33, 96, 20, 89, 88], ⟨347, true, (226251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 2, 95, 30, 101, 15, 94], ⟨236, true, (3883/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [66, 78, 24, 98, 42, 15, 44], ⟨247, true, (369133/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 79, 25, 99, 100, 28, 50], ⟨467, true, (141253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [68, 80, 26, 100, 43, 86, 14], ⟨478, true, (164451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 29, 36, 96, 98, 92, 43], ⟨368, true, (28807/250000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (28807/250000)⟩, ⟨478, true, (164451/1000000)⟩, ⟨467, true, (141253/1000000)⟩, ⟨247, true, (369133/1000000)⟩, ⟨236, true, (3883/31250)⟩, ⟨347, true, (226251/1000000)⟩, ⟨267, true, (10871/100000)⟩, ⟨568, true, (107969/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 81, 36, 37, 48, 85, 16], ⟨469, true, (171051/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [65, 82, 37, 38, 39, 81, 80], ⟨679, true, (101503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 32, 94, 34, 108, 48, 107], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [64, 86, 52, 43, 16, 27], ⟨17, true, (179533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [65, 87, 53, 44, 16, 58], ⟨347, false, (467877/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [65, 14, 96, 97, 52, 23], ⟨356, true, (176521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 89, 92, 95, 32, 110, 19], ⟨37, true, (204679/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 87, 91, 93, 52, 29, 28], ⟨78, true, (75239/200000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (75239/200000)⟩, ⟨37, true, (204679/500000)⟩, ⟨356, true, (176521/1000000)⟩, ⟨347, false, (467877/1000000)⟩, ⟨17, true, (179533/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (101503/1000000)⟩, ⟨469, true, (171051/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [66, 88, 92, 94, 101, 52, 49], ⟨378, true, (32657/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 88, 91, 38, 56, 53, 26], ⟨137, true, (72787/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 89, 92, 39, 4, 10, 101], ⟨367, true, (53893/500000)⟩⟩, ⟨.polynomial 49, [17, 9], ⟨249, true, (717063/1000000)⟩⟩, ⟨.polynomial 50, [1, 22], ⟨135, true, (720433/1000000)⟩⟩, ⟨.polynomial 51, [10, 116, 110], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 52, [117, 114, 22], ⟨48, true, (346731/1000000)⟩⟩, ⟨.polynomial 53, [117, 11, 98], ⟨15, true, (365533/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (365533/1000000)⟩, ⟨48, true, (346731/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (720433/1000000)⟩, ⟨249, true, (717063/1000000)⟩, ⟨367, true, (53893/500000)⟩, ⟨137, true, (72787/200000)⟩, ⟨378, true, (32657/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨15, true, (365533/1000000)⟩, ⟨48, true, (346731/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (720433/1000000)⟩, ⟨249, true, (717063/1000000)⟩, ⟨367, true, (53893/500000)⟩, ⟨137, true, (72787/200000)⟩, ⟨378, true, (32657/200000)⟩, ⟨78, true, (75239/200000)⟩, ⟨37, true, (204679/500000)⟩, ⟨356, true, (176521/1000000)⟩, ⟨347, false, (467877/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (171051/500000)⟩, ⟨368, true, (28807/250000)⟩, ⟨478, true, (164451/1000000)⟩, ⟨467, true, (141253/1000000)⟩, ⟨247, true, (369133/1000000)⟩, ⟨236, true, (3883/31250)⟩, ⟨347, true, (226251/1000000)⟩, ⟨267, true, (10871/100000)⟩, ⟨468, true, (160731/1000000)⟩, ⟨169, true, (77421/500000)⟩, ⟨156, true, (175019/500000)⟩, ⟨345, false, (281113/1000000)⟩, ⟨13, true, (35453/100000)⟩, ⟨248, true, (166963/1000000)⟩, ⟨359, true, (422319/1000000)⟩, ⟨245, true, (334947/1000000)⟩, ⟨49, true, (222843/500000)⟩, ⟨379, true, (134433/1000000)⟩, ⟨456, true, (148947/1000000)⟩, ⟨289, true, (93303/200000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨349, false, (482877257/625000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 34, 35, 41, 43, 47, 49, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [18, 75, 10], ⟨235, true, (393777/1000000)⟩⟩, ⟨.polynomial 80, [19, 21, 6], ⟨237, true, (21297/62500)⟩⟩, ⟨.polynomial 2, [21, 32, 65], ⟨349, true, (113421/250000)⟩⟩, ⟨.polynomial 57, [74, 17, 63], ⟨138, true, (75307/250000)⟩⟩, ⟨.polynomial 58, [75, 74, 26], ⟨139, true, (170421/500000)⟩⟩, ⟨.polynomial 59, [20, 68, 64], ⟨489, true, (350451/1000000)⟩⟩, ⟨.polynomial 60, [91, 9, 31, 5, 61], ⟨123, true, (239969/1000000)⟩⟩, ⟨.polynomial 61, [90, 78, 32, 17, 49], ⟨36, true, (140291/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (140291/1000000)⟩, ⟨123, true, (239969/1000000)⟩, ⟨489, true, (350451/1000000)⟩, ⟨139, true, (170421/500000)⟩, ⟨138, true, (75307/250000)⟩, ⟨349, true, (113421/250000)⟩, ⟨237, true, (21297/62500)⟩, ⟨235, true, (393777/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [82, 4, 80, 11, 43], ⟨358, true, (151013/1000000)⟩⟩, ⟨.polynomial 9, [81, 4, 6, 5, 44], ⟨389, true, (233509/1000000)⟩⟩, ⟨.polynomial 12, [87, 4, 36, 74, 56], ⟨148, true, (17483/62500)⟩⟩, ⟨.polynomial 81, [28, 5, 37, 74, 57], ⟨478, true, (82773/500000)⟩⟩, ⟨.polynomial 82, [95, 81, 12, 86, 54], ⟨45, true, (261839/1000000)⟩⟩, ⟨.polynomial 13, [96, 75, 94, 16, 65], ⟨357, true, (19511/100000)⟩⟩, ⟨.polynomial 62, [39, 37, 14, 85, 56], ⟨16, true, (183623/1000000)⟩⟩, ⟨.polynomial 15, [40, 77, 15, 21, 57], ⟨17, true, (24101/125000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (24101/125000)⟩, ⟨16, true, (183623/1000000)⟩, ⟨357, true, (19511/100000)⟩, ⟨45, true, (261839/1000000)⟩, ⟨478, true, (82773/500000)⟩, ⟨148, true, (17483/62500)⟩, ⟨389, true, (233509/1000000)⟩, ⟨358, true, (151013/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [22, 79, 46, 81, 27], ⟨179, true, (4953/50000)⟩⟩, ⟨.polynomial 17, [21, 76, 49, 80, 55], ⟨279, true, (11121/62500)⟩⟩, ⟨.polynomial 19, [92, 2, 87, 27, 91, 99, 60], ⟨47, true, (218299/1000000)⟩⟩, ⟨.polynomial 63, [22, 31, 19, 37, 44, 94, 74], ⟨126, true, (95767/500000)⟩⟩, ⟨.polynomial 64, [87, 38, 11, 96, 92, 95, 44], ⟨268, true, (121833/1000000)⟩⟩, ⟨.polynomial 65, [8, 92, 52, 46, 103, 24, 56], ⟨56, true, (199941/1000000)⟩⟩, ⟨.polynomial 84, [9, 18, 89, 47, 23, 25, 57], ⟨58, true, (250791/500000)⟩⟩, ⟨.polynomial 85, [105, 29, 39, 48, 4, 94, 58], ⟨67, true, (144557/1000000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (144557/1000000)⟩, ⟨58, true, (250791/500000)⟩, ⟨56, true, (199941/1000000)⟩, ⟨268, true, (121833/1000000)⟩, ⟨126, true, (95767/500000)⟩, ⟨47, true, (218299/1000000)⟩, ⟨279, true, (11121/62500)⟩, ⟨179, true, (4953/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [106, 19, 37, 49, 53, 95, 59], ⟨69, true, (26967/100000)⟩⟩, ⟨.polynomial 67, [51, 20, 19, 18, 29, 21, 60], ⟨289, true, (30947/62500)⟩⟩, ⟨.polynomial 68, [52, 96, 20, 44, 30, 40, 70], ⟨346, true, (1619/10000)⟩⟩, ⟨.polynomial 69, [55, 97, 102, 24, 103, 54, 75], ⟨456, true, (76487/500000)⟩⟩, ⟨.polynomial 70, [31, 110, 28, 1, 53, 0, 83], ⟨146, true, (52387/250000)⟩⟩, ⟨.polynomial 71, [110, 23, 37, 95, 6, 92, 82], ⟨578, true, (137897/1000000)⟩⟩, ⟨.polynomial 86, [102, 13, 24, 36, 20, 95, 73], ⟨178, true, (25639/125000)⟩⟩, ⟨.polynomial 72, [105, 91, 100, 45, 34, 52, 66], ⟨568, true, (223127/1000000)⟩⟩]
def state23 : List Endpoint := [⟨568, true, (223127/1000000)⟩, ⟨178, true, (25639/125000)⟩, ⟨578, true, (137897/1000000)⟩, ⟨146, true, (52387/250000)⟩, ⟨456, true, (76487/500000)⟩, ⟨346, true, (1619/10000)⟩, ⟨289, true, (30947/62500)⟩, ⟨69, true, (26967/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [21, 102, 28, 45, 104, 54, 67], ⟨689, true, (198981/1000000)⟩⟩, ⟨.polynomial 30, [116, 16, 33, 63, 58, 94, 75], ⟨79, true, (167379/1000000)⟩⟩, ⟨.polynomial 31, [37, 93, 30, 95, 25, 17, 71], ⟨379, true, (136063/1000000)⟩⟩, ⟨.polynomial 74, [27, 117, 8], ⟨34, true, (395191/1000000)⟩⟩, ⟨.polynomial 32, [17, 2, 99], ⟨49, true, (239339/500000)⟩⟩, ⟨.polynomial 33, [118, 21, 99], ⟨15, true, (47351/125000)⟩⟩, ⟨.polynomial 75, [16, 117, 6], ⟨58, true, (129017/250000)⟩⟩, ⟨.polynomial 76, [24, 118, 99], ⟨18, true, (369623/1000000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (369623/1000000)⟩, ⟨58, true, (129017/250000)⟩, ⟨15, true, (47351/125000)⟩, ⟨49, true, (239339/500000)⟩, ⟨34, true, (395191/1000000)⟩, ⟨379, true, (136063/1000000)⟩, ⟨79, true, (167379/1000000)⟩, ⟨689, true, (198981/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨18, true, (369623/1000000)⟩, ⟨58, true, (129017/250000)⟩, ⟨15, true, (47351/125000)⟩, ⟨49, true, (239339/500000)⟩, ⟨34, true, (395191/1000000)⟩, ⟨379, true, (136063/1000000)⟩, ⟨79, true, (167379/1000000)⟩, ⟨689, true, (198981/1000000)⟩, ⟨178, true, (25639/125000)⟩, ⟨578, true, (137897/1000000)⟩, ⟨146, true, (52387/250000)⟩, ⟨456, true, (76487/500000)⟩, ⟨346, true, (1619/10000)⟩, ⟨289, true, (30947/62500)⟩, ⟨69, true, (26967/100000)⟩, ⟨67, true, (144557/1000000)⟩, ⟨268, true, (121833/1000000)⟩, ⟨126, true, (95767/500000)⟩, ⟨279, true, (11121/62500)⟩, ⟨179, true, (4953/50000)⟩, ⟨17, true, (24101/125000)⟩, ⟨357, true, (19511/100000)⟩, ⟨478, true, (82773/500000)⟩, ⟨389, true, (233509/1000000)⟩, ⟨36, true, (140291/1000000)⟩, ⟨139, true, (170421/500000)⟩, ⟨138, true, (75307/250000)⟩, ⟨237, true, (21297/62500)⟩, ⟨48, true, (346731/1000000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (720433/1000000)⟩, ⟨249, true, (717063/1000000)⟩, ⟨137, true, (72787/200000)⟩, ⟨378, true, (32657/200000)⟩, ⟨78, true, (75239/200000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (171051/500000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 26, 28, 30, 32, 35, 36, 38, 41, 42, 43, 44, 46, 47, 48, 52, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [80, 14, 7], ⟨89, true, (561651/1000000)⟩⟩, ⟨.polynomial 78, [78, 77, 12], ⟨245, true, (169487/500000)⟩⟩, ⟨.polynomial 38, [23, 7, 66], ⟨359, true, (424173/1000000)⟩⟩, ⟨.polynomial 87, [70, 69, 22], ⟨149, true, (14253/50000)⟩⟩, ⟨.polynomial 41, [26, 70, 66], ⟨489, true, (175773/500000)⟩⟩, ⟨.polynomial 88, [70, 14, 13], ⟨158, true, (436009/1000000)⟩⟩, ⟨.polynomial 79, [34, 67], ⟨248, true, (10741/62500)⟩⟩, ⟨.polynomial 45, [9], ⟨13, true, (47351/125000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (47351/125000)⟩, ⟨248, true, (10741/62500)⟩, ⟨158, true, (436009/1000000)⟩, ⟨489, true, (175773/500000)⟩, ⟨149, true, (14253/50000)⟩, ⟨359, true, (424173/1000000)⟩, ⟨245, true, (169487/500000)⟩, ⟨89, true, (561651/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [38], ⟨345, false, (279567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [68, 21, 92, 33, 11, 39, 79], ⟨156, true, (35627/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 22, 93, 34, 92, 31, 79], ⟨567, true, (4233/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [70, 23, 94, 35, 92, 36, 7], ⟨169, true, (4013/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 83, 26, 36, 40, 85, 7], ⟨468, true, (83639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 84, 27, 37, 47, 46, 75], ⟨678, true, (18649/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 34, 96, 49, 90, 31], ⟨267, true, (22241/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 35, 97, 19, 90, 89], ⟨347, true, (229141/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (229141/1000000)⟩, ⟨267, true, (22241/200000)⟩, ⟨678, true, (18649/125000)⟩, ⟨468, true, (83639/500000)⟩, ⟨169, true, (4013/25000)⟩, ⟨567, true, (4233/40000)⟩, ⟨156, true, (35627/100000)⟩, ⟨345, false, (279567/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [71, 81, 36, 98, 17, 10], ⟨578, true, (137979/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [71, 81, 23, 99, 46, 15, 48], ⟨247, true, (93517/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [72, 82, 24, 100, 101, 29, 54], ⟨467, true, (9039/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 5, 99, 34, 105, 46, 98], ⟨236, true, (125381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 30, 37, 97, 99, 93, 46], ⟨368, true, (57731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 87, 39, 3, 70], ⟨279, false, (408157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [71, 88, 40, 4, 15, 17], ⟨478, true, (16851/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [71, 86, 39, 40, 54, 19, 18], ⟨469, true, (175021/500000)⟩⟩]
def state27 : List Endpoint := [⟨469, true, (175021/500000)⟩, ⟨478, true, (16851/100000)⟩, ⟨279, false, (408157/1000000)⟩, ⟨368, true, (57731/500000)⟩, ⟨236, true, (125381/1000000)⟩, ⟨467, true, (9039/62500)⟩, ⟨247, true, (93517/250000)⟩, ⟨578, true, (137979/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [72, 87, 40, 41, 42, 43, 86], ⟨679, true, (12951/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 35, 97, 37, 111, 54, 110], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [72, 91, 58, 47, 18, 28], ⟨17, true, (100521/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [73, 92, 59, 48, 18, 66], ⟨347, false, (114131/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 16, 99, 100, 58, 25], ⟨356, true, (88523/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 96, 98, 33, 113, 21], ⟨37, true, (53533/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 49, 96, 97, 58, 30, 29], ⟨78, true, (396017/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 50, 97, 98, 104, 57, 54], ⟨378, true, (6611/40000)⟩⟩]
def state28 : List Endpoint := [⟨378, true, (6611/40000)⟩, ⟨78, true, (396017/1000000)⟩, ⟨37, true, (53533/125000)⟩, ⟨356, true, (88523/500000)⟩, ⟨347, false, (114131/250000)⟩, ⟨17, true, (100521/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (12951/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨378, true, (6611/40000)⟩, ⟨78, true, (396017/1000000)⟩, ⟨37, true, (53533/125000)⟩, ⟨356, true, (88523/500000)⟩, ⟨347, false, (114131/250000)⟩, ⟨17, true, (100521/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (12951/125000)⟩, ⟨469, true, (175021/500000)⟩, ⟨478, true, (16851/100000)⟩, ⟨279, false, (408157/1000000)⟩, ⟨368, true, (57731/500000)⟩, ⟨236, true, (125381/1000000)⟩, ⟨467, true, (9039/62500)⟩, ⟨247, true, (93517/250000)⟩, ⟨578, true, (137979/1000000)⟩, ⟨347, true, (229141/1000000)⟩, ⟨267, true, (22241/200000)⟩, ⟨678, true, (18649/125000)⟩, ⟨468, true, (83639/500000)⟩, ⟨169, true, (4013/25000)⟩, ⟨567, true, (4233/40000)⟩, ⟨156, true, (35627/100000)⟩, ⟨345, false, (279567/1000000)⟩, ⟨13, true, (47351/125000)⟩, ⟨248, true, (10741/62500)⟩, ⟨149, true, (14253/50000)⟩, ⟨359, true, (424173/1000000)⟩, ⟨245, true, (169487/500000)⟩, ⟨89, true, (561651/1000000)⟩, ⟨49, true, (239339/500000)⟩, ⟨379, true, (136063/1000000)⟩, ⟨456, true, (76487/500000)⟩, ⟨289, true, (30947/62500)⟩, ⟨268, true, (121833/1000000)⟩, ⟨139, true, (170421/500000)⟩, ⟨138, true, (75307/250000)⟩, ⟨135, true, (720433/1000000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 35, 37, 43, 45, 48, 57, 58, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [41, 63, 65, 15, 37, 36, 35], ⟨137, true, (18403/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [42, 64, 66, 16, 4, 12, 73], ⟨367, true, (26973/250000)⟩⟩, ⟨.polynomial 49, [19, 9], ⟨249, true, (721663/1000000)⟩⟩, ⟨.polynomial 50, [1, 24], ⟨135, true, (720567/1000000)⟩⟩, ⟨.polynomial 51, [10, 88, 82], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 52, [89, 86, 24], ⟨48, true, (176639/500000)⟩⟩, ⟨.polynomial 53, [89, 11, 72], ⟨15, true, (193521/500000)⟩⟩, ⟨.polynomial 55, [19, 84, 10], ⟨235, true, (395427/1000000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (395427/1000000)⟩, ⟨15, true, (193521/500000)⟩, ⟨48, true, (176639/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (720567/1000000)⟩, ⟨249, true, (721663/1000000)⟩, ⟨367, true, (26973/250000)⟩, ⟨137, true, (18403/50000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [20, 25, 6], ⟨237, true, (172239/500000)⟩⟩, ⟨.polynomial 89, [26, 43, 27], ⟨278, true, (38223/100000)⟩⟩, ⟨.polynomial 2, [26, 41, 77], ⟨349, true, (114551/250000)⟩⟩, ⟨.polynomial 57, [84, 22, 75], ⟨138, true, (150731/500000)⟩⟩, ⟨.polynomial 58, [85, 84, 32], ⟨139, true, (8663/25000)⟩⟩, ⟨.polynomial 59, [22, 80, 76], ⟨489, true, (35451/100000)⟩⟩, ⟨.polynomial 60, [100, 10, 38, 6, 73], ⟨123, true, (125907/500000)⟩⟩, ⟨.polynomial 90, [39, 13, 17, 88, 54], ⟨36, true, (36899/250000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (36899/250000)⟩, ⟨123, true, (125907/500000)⟩, ⟨489, true, (35451/100000)⟩, ⟨139, true, (8663/25000)⟩, ⟨138, true, (150731/500000)⟩, ⟨349, true, (114551/250000)⟩, ⟨278, true, (38223/100000)⟩, ⟨237, true, (172239/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [92, 4, 90, 12, 56], ⟨358, true, (37769/250000)⟩⟩, ⟨.polynomial 9, [91, 4, 6, 5, 57], ⟨389, true, (236279/1000000)⟩⟩, ⟨.polynomial 12, [97, 4, 43, 44, 68], ⟨148, true, (285101/1000000)⟩⟩, ⟨.polynomial 82, [104, 90, 12, 95, 66], ⟨45, true, (8291/31250)⟩⟩, ⟨.polynomial 13, [105, 86, 103, 16, 76], ⟨357, true, (195129/1000000)⟩⟩, ⟨.polynomial 62, [45, 43, 14, 94, 68], ⟨16, true, (198559/1000000)⟩⟩, ⟨.polynomial 15, [46, 88, 15, 21, 69], ⟨17, true, (206377/1000000)⟩⟩, ⟨.polynomial 91, [37, 86, 13, 90, 33], ⟨478, true, (6893/40000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (6893/40000)⟩, ⟨17, true, (206377/1000000)⟩, ⟨16, true, (198559/1000000)⟩, ⟨357, true, (195129/1000000)⟩, ⟨45, true, (8291/31250)⟩, ⟨148, true, (285101/1000000)⟩, ⟨389, true, (236279/1000000)⟩, ⟨358, true, (37769/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 83, [23, 91, 55, 92, 28], ⟨179, true, (12837/125000)⟩⟩, ⟨.polynomial 17, [22, 88, 58, 92, 68], ⟨279, true, (45733/250000)⟩⟩, ⟨.polynomial 19, [102, 3, 97, 28, 101, 109, 73], ⟨47, true, (226617/1000000)⟩⟩, ⟨.polynomial 63, [23, 33, 20, 39, 51, 104, 86], ⟨126, true, (198119/1000000)⟩⟩, ⟨.polynomial 64, [97, 40, 11, 106, 102, 105, 51], ⟨268, true, (61451/500000)⟩⟩, ⟨.polynomial 92, [24, 102, 107, 53, 113, 14, 69], ⟨26, true, (967/8000)⟩⟩, ⟨.polynomial 65, [10, 103, 62, 54, 114, 26, 70], ⟨56, true, (207537/1000000)⟩⟩, ⟨.polynomial 85, [115, 30, 44, 55, 4, 104, 71], ⟨67, true, (15269/100000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (15269/100000)⟩, ⟨56, true, (207537/1000000)⟩, ⟨26, true, (967/8000)⟩, ⟨268, true, (61451/500000)⟩, ⟨126, true, (198119/1000000)⟩, ⟨47, true, (226617/1000000)⟩, ⟨279, true, (45733/250000)⟩, ⟨179, true, (12837/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [116, 19, 40, 56, 62, 105, 72], ⟨69, true, (290349/1000000)⟩⟩, ⟨.polynomial 67, [58, 20, 19, 18, 30, 21, 73], ⟨289, true, (508149/1000000)⟩⟩, ⟨.polynomial 68, [59, 106, 20, 46, 31, 45, 82], ⟨346, true, (657/4000)⟩⟩, ⟨.polynomial 69, [63, 107, 112, 24, 113, 62, 87], ⟨456, true, (9643/62500)⟩⟩, ⟨.polynomial 93, [60, 44, 23, 120, 118, 1, 94], ⟨146, true, (223449/1000000)⟩⟩, ⟨.polynomial 94, [31, 102, 23, 120, 66, 107, 94], ⟨578, true, (35631/250000)⟩⟩, ⟨.polynomial 73, [19, 110, 26, 46, 112, 58, 78], ⟨689, true, (203837/1000000)⟩⟩, ⟨.polynomial 30, [124, 14, 32, 70, 63, 104, 86], ⟨79, true, (5523/31250)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (5523/31250)⟩, ⟨689, true, (203837/1000000)⟩, ⟨578, true, (35631/250000)⟩, ⟨146, true, (223449/1000000)⟩, ⟨456, true, (9643/62500)⟩, ⟨346, true, (657/4000)⟩, ⟨289, true, (508149/1000000)⟩, ⟨69, true, (290349/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨79, true, (5523/31250)⟩, ⟨689, true, (203837/1000000)⟩, ⟨578, true, (35631/250000)⟩, ⟨146, true, (223449/1000000)⟩, ⟨456, true, (9643/62500)⟩, ⟨346, true, (657/4000)⟩, ⟨289, true, (508149/1000000)⟩, ⟨69, true, (290349/1000000)⟩, ⟨67, true, (15269/100000)⟩, ⟨56, true, (207537/1000000)⟩, ⟨26, true, (967/8000)⟩, ⟨268, true, (61451/500000)⟩, ⟨126, true, (198119/1000000)⟩, ⟨47, true, (226617/1000000)⟩, ⟨279, true, (45733/250000)⟩, ⟨179, true, (12837/125000)⟩, ⟨478, true, (6893/40000)⟩, ⟨17, true, (206377/1000000)⟩, ⟨16, true, (198559/1000000)⟩, ⟨357, true, (195129/1000000)⟩, ⟨389, true, (236279/1000000)⟩, ⟨358, true, (37769/250000)⟩, ⟨36, true, (36899/250000)⟩, ⟨139, true, (8663/25000)⟩, ⟨138, true, (150731/500000)⟩, ⟨237, true, (172239/500000)⟩, ⟨48, true, (176639/500000)⟩, ⟨135, true, (720567/1000000)⟩, ⟨249, true, (721663/1000000)⟩, ⟨137, true, (18403/50000)⟩, ⟨378, true, (6611/40000)⟩, ⟨78, true, (396017/1000000)⟩, ⟨469, true, (175021/500000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 27, 28, 31, 34, 36, 37, 39, 40, 41, 48, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [27, 58, 24, 60, 21, 15, 37], ⟨379, true, (136793/1000000)⟩⟩, ⟨.polynomial 95, [11, 80, 74], ⟨24, true, (491/1600)⟩⟩, ⟨.polynomial 74, [24, 81, 7], ⟨34, true, (202423/500000)⟩⟩, ⟨.polynomial 32, [16, 3, 65], ⟨49, true, (496353/1000000)⟩⟩, ⟨.polynomial 33, [82, 21, 65], ⟨15, true, (392377/1000000)⟩⟩, ⟨.polynomial 34, [83, 5, 65], ⟨59, true, (22671/62500)⟩⟩, ⟨.polynomial 76, [24, 82, 65], ⟨18, true, (384559/1000000)⟩⟩, ⟨.polynomial 77, [83, 14, 8], ⟨89, true, (293593/500000)⟩⟩]
def state34 : List Endpoint := [⟨89, true, (293593/500000)⟩, ⟨18, true, (384559/1000000)⟩, ⟨59, true, (22671/62500)⟩, ⟨15, true, (392377/1000000)⟩, ⟨49, true, (496353/1000000)⟩, ⟨34, true, (202423/500000)⟩, ⟨24, true, (491/1600)⟩, ⟨379, true, (136793/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 78, [81, 80, 12], ⟨245, true, (5317/15625)⟩⟩, ⟨.polynomial 38, [28, 8, 69], ⟨359, true, (212461/500000)⟩⟩, ⟨.polynomial 87, [73, 72, 25], ⟨149, true, (36087/125000)⟩⟩, ⟨.polynomial 41, [27, 73, 69], ⟨489, true, (14333/40000)⟩⟩, ⟨.polynomial 79, [38, 69], ⟨248, true, (175101/1000000)⟩⟩, ⟨.polynomial 45, [8], ⟨13, true, (392377/1000000)⟩⟩, ⟨.polynomial 47, [41], ⟨345, false, (279433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 20, 94, 37, 10, 42, 81], ⟨156, true, (359613/1000000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (359613/1000000)⟩, ⟨345, false, (279433/1000000)⟩, ⟨13, true, (392377/1000000)⟩, ⟨248, true, (175101/1000000)⟩, ⟨489, true, (14333/40000)⟩, ⟨149, true, (36087/125000)⟩, ⟨359, true, (212461/500000)⟩, ⟨245, true, (5317/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [71, 21, 95, 38, 94, 35, 81], ⟨567, true, (105827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [72, 22, 96, 39, 94, 40, 6], ⟨169, true, (163853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 85, 25, 40, 44, 87, 6], ⟨468, true, (85809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [72, 86, 26, 41, 50, 49, 77], ⟨678, true, (153999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 81, 37, 98, 30, 92, 32], ⟨267, true, (56137/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 82, 38, 99, 18, 92, 91], ⟨347, true, (11527/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 82, 22, 100, 20, 13, 50], ⟨247, true, (37603/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [73, 83, 23, 101, 102, 27, 55], ⟨467, true, (73503/500000)⟩⟩]
def state36 : List Endpoint := [⟨467, true, (73503/500000)⟩, ⟨247, true, (37603/100000)⟩, ⟨347, true, (11527/50000)⟩, ⟨267, true, (56137/500000)⟩, ⟨678, true, (153999/1000000)⟩, ⟨468, true, (85809/500000)⟩, ⟨169, true, (163853/1000000)⟩, ⟨567, true, (105827/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 4, 100, 32, 105, 49, 99], ⟨236, true, (31467/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 28, 37, 98, 100, 94, 49], ⟨368, true, (115487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [71, 88, 40, 3, 71], ⟨279, false, (81239/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [72, 89, 41, 4, 14, 15], ⟨478, true, (43139/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [72, 87, 39, 40, 56, 17, 16], ⟨469, true, (355091/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [73, 88, 40, 41, 43, 44, 87], ⟨679, true, (20947/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [72, 91, 59, 49, 16, 25], ⟨17, true, (210123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [73, 92, 60, 50, 16, 66], ⟨347, false, (454351/1000000)⟩⟩]
def state37 : List Endpoint := [⟨347, false, (454351/1000000)⟩, ⟨17, true, (210123/1000000)⟩, ⟨679, true, (20947/200000)⟩, ⟨469, true, (355091/1000000)⟩, ⟨478, true, (43139/250000)⟩, ⟨279, false, (81239/200000)⟩, ⟨368, true, (115487/1000000)⟩, ⟨236, true, (31467/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 14, 99, 100, 59, 22], ⟨356, true, (177183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 96, 98, 30, 113, 19], ⟨37, true, (438551/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 49, 96, 97, 60, 27, 26], ⟨78, true, (408237/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 50, 97, 98, 104, 59, 55], ⟨378, true, (165897/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 94, 96, 38, 63, 60, 59], ⟨137, true, (369717/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [73, 95, 97, 39, 4, 11, 104], ⟨367, true, (53957/500000)⟩⟩, ⟨.polynomial 49, [17, 8], ⟨249, true, (723859/1000000)⟩⟩, ⟨.polynomial 50, [1, 22], ⟨135, true, (720591/1000000)⟩⟩]
def state38 : List Endpoint := [⟨135, true, (720591/1000000)⟩, ⟨249, true, (723859/1000000)⟩, ⟨367, true, (53957/500000)⟩, ⟨137, true, (369717/1000000)⟩, ⟨378, true, (165897/1000000)⟩, ⟨78, true, (408237/1000000)⟩, ⟨37, true, (438551/1000000)⟩, ⟨356, true, (177183/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨135, true, (720591/1000000)⟩, ⟨249, true, (723859/1000000)⟩, ⟨367, true, (53957/500000)⟩, ⟨137, true, (369717/1000000)⟩, ⟨378, true, (165897/1000000)⟩, ⟨78, true, (408237/1000000)⟩, ⟨37, true, (438551/1000000)⟩, ⟨356, true, (177183/1000000)⟩, ⟨347, false, (454351/1000000)⟩, ⟨17, true, (210123/1000000)⟩, ⟨469, true, (355091/1000000)⟩, ⟨478, true, (43139/250000)⟩, ⟨279, false, (81239/200000)⟩, ⟨368, true, (115487/1000000)⟩, ⟨236, true, (31467/250000)⟩, ⟨467, true, (73503/500000)⟩, ⟨247, true, (37603/100000)⟩, ⟨347, true, (11527/50000)⟩, ⟨267, true, (56137/500000)⟩, ⟨678, true, (153999/1000000)⟩, ⟨468, true, (85809/500000)⟩, ⟨169, true, (163853/1000000)⟩, ⟨156, true, (359613/1000000)⟩, ⟨345, false, (279433/1000000)⟩, ⟨13, true, (392377/1000000)⟩, ⟨248, true, (175101/1000000)⟩, ⟨149, true, (36087/125000)⟩, ⟨359, true, (212461/500000)⟩, ⟨245, true, (5317/15625)⟩, ⟨89, true, (293593/500000)⟩, ⟨59, true, (22671/62500)⟩, ⟨49, true, (496353/1000000)⟩, ⟨24, true, (491/1600)⟩, ⟨379, true, (136793/1000000)⟩, ⟨456, true, (9643/62500)⟩, ⟨289, true, (508149/1000000)⟩, ⟨56, true, (207537/1000000)⟩, ⟨26, true, (967/8000)⟩, ⟨268, true, (61451/500000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 38, 39, 44, 46, 49, 50, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [85, 82, 20], ⟨48, true, (178809/500000)⟩⟩, ⟨.polynomial 53, [85, 10, 68], ⟨15, true, (396123/1000000)⟩⟩, ⟨.polynomial 55, [16, 80, 9], ⟨235, true, (396051/1000000)⟩⟩, ⟨.polynomial 80, [17, 21, 5], ⟨237, true, (43257/125000)⟩⟩, ⟨.polynomial 89, [22, 42, 23], ⟨278, true, (15567/40000)⟩⟩, ⟨.polynomial 2, [22, 38, 73], ⟨349, true, (460333/1000000)⟩⟩, ⟨.polynomial 57, [80, 19, 71], ⟨138, true, (301487/1000000)⟩⟩, ⟨.polynomial 58, [81, 80, 28], ⟨139, true, (349853/1000000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (349853/1000000)⟩, ⟨138, true, (301487/1000000)⟩, ⟨349, true, (460333/1000000)⟩, ⟨278, true, (15567/40000)⟩, ⟨237, true, (43257/125000)⟩, ⟨235, true, (396051/1000000)⟩, ⟨15, true, (396123/1000000)⟩, ⟨48, true, (178809/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [19, 76, 72], ⟨489, true, (89639/250000)⟩⟩, ⟨.polynomial 60, [96, 9, 33, 6, 69], ⟨123, true, (258333/1000000)⟩⟩, ⟨.polynomial 90, [34, 12, 16, 84, 50], ⟨36, true, (152039/1000000)⟩⟩, ⟨.polynomial 7, [88, 4, 86, 11, 52], ⟨358, true, (37771/250000)⟩⟩, ⟨.polynomial 9, [87, 4, 6, 5, 53], ⟨389, true, (47523/200000)⟩⟩, ⟨.polynomial 10, [13, 86, 40, 87, 60], ⟨356, true, (177187/1000000)⟩⟩, ⟨.polynomial 12, [94, 5, 39, 40, 65], ⟨148, true, (289501/1000000)⟩⟩, ⟨.polynomial 82, [101, 87, 13, 92, 63], ⟨45, true, (266779/1000000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (266779/1000000)⟩, ⟨148, true, (289501/1000000)⟩, ⟨356, true, (177187/1000000)⟩, ⟨389, true, (47523/200000)⟩, ⟨358, true, (37771/250000)⟩, ⟨36, true, (152039/1000000)⟩, ⟨123, true, (258333/1000000)⟩, ⟨489, true, (89639/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [102, 83, 100, 16, 73], ⟨357, true, (195133/1000000)⟩⟩, ⟨.polynomial 62, [41, 39, 15, 91, 65], ⟨16, true, (103339/500000)⟩⟩, ⟨.polynomial 15, [42, 85, 16, 21, 66], ⟨17, true, (212487/1000000)⟩⟩, ⟨.polynomial 91, [35, 83, 14, 87, 31], ⟨478, true, (43799/250000)⟩⟩, ⟨.polynomial 83, [23, 88, 53, 89, 28], ⟨179, true, (25919/250000)⟩⟩, ⟨.polynomial 17, [22, 85, 56, 89, 65], ⟨279, true, (2894/15625)⟩⟩, ⟨.polynomial 96, [96, 52, 95, 20, 14, 58, 82], ⟨169, true, (83151/500000)⟩⟩, ⟨.polynomial 19, [100, 4, 95, 29, 99, 107, 71], ⟨47, true, (230937/1000000)⟩⟩]
def state41 : List Endpoint := [⟨47, true, (230937/1000000)⟩, ⟨169, true, (83151/500000)⟩, ⟨279, true, (2894/15625)⟩, ⟨179, true, (25919/250000)⟩, ⟨478, true, (43799/250000)⟩, ⟨17, true, (212487/1000000)⟩, ⟨16, true, (103339/500000)⟩, ⟨357, true, (195133/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [24, 61, 22, 38, 48, 102, 84], ⟨126, true, (201461/1000000)⟩⟩, ⟨.polynomial 64, [95, 39, 13, 104, 100, 103, 48], ⟨268, true, (61563/500000)⟩⟩, ⟨.polynomial 92, [58, 100, 105, 50, 111, 16, 67], ⟨26, true, (30879/250000)⟩⟩, ⟨.polynomial 65, [11, 101, 61, 51, 112, 27, 68], ⟨56, true, (211323/1000000)⟩⟩, ⟨.polynomial 85, [113, 31, 43, 52, 4, 102, 69], ⟨67, true, (157479/1000000)⟩⟩, ⟨.polynomial 66, [114, 21, 39, 53, 60, 103, 70], ⟨69, true, (151197/500000)⟩⟩, ⟨.polynomial 67, [55, 22, 21, 20, 31, 23, 71], ⟨289, true, (516117/1000000)⟩⟩, ⟨.polynomial 97, [30, 104, 22, 20, 62, 44, 85], ⟨346, true, (83037/500000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (83037/500000)⟩, ⟨289, true, (516117/1000000)⟩, ⟨69, true, (151197/500000)⟩, ⟨67, true, (157479/1000000)⟩, ⟨56, true, (211323/1000000)⟩, ⟨26, true, (30879/250000)⟩, ⟨268, true, (61563/500000)⟩, ⟨126, true, (201461/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨346, true, (83037/500000)⟩, ⟨289, true, (516117/1000000)⟩, ⟨69, true, (151197/500000)⟩, ⟨67, true, (157479/1000000)⟩, ⟨56, true, (211323/1000000)⟩, ⟨26, true, (30879/250000)⟩, ⟨268, true, (61563/500000)⟩, ⟨126, true, (201461/1000000)⟩, ⟨47, true, (230937/1000000)⟩, ⟨169, true, (83151/500000)⟩, ⟨279, true, (2894/15625)⟩, ⟨179, true, (25919/250000)⟩, ⟨478, true, (43799/250000)⟩, ⟨17, true, (212487/1000000)⟩, ⟨16, true, (103339/500000)⟩, ⟨357, true, (195133/1000000)⟩, ⟨148, true, (289501/1000000)⟩, ⟨356, true, (177187/1000000)⟩, ⟨389, true, (47523/200000)⟩, ⟨358, true, (37771/250000)⟩, ⟨36, true, (152039/1000000)⟩, ⟨489, true, (89639/250000)⟩, ⟨139, true, (349853/1000000)⟩, ⟨138, true, (301487/1000000)⟩, ⟨349, true, (460333/1000000)⟩, ⟨237, true, (43257/125000)⟩, ⟨15, true, (396123/1000000)⟩, ⟨48, true, (178809/500000)⟩, ⟨135, true, (720591/1000000)⟩, ⟨249, true, (723859/1000000)⟩, ⟨137, true, (369717/1000000)⟩, ⟨378, true, (165897/1000000)⟩, ⟨78, true, (408237/1000000)⟩, ⟨469, true, (355091/1000000)⟩, ⟨13, true, (392377/1000000)⟩, ⟨359, true, (212461/500000)⟩, ⟨245, true, (5317/15625)⟩, ⟨89, true, (293593/500000)⟩, ⟨379, true, (136793/1000000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨124, false, (34484893167/40000000000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 37, 42, 56, 59, 60, 61, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 69, [36, 72, 77, 24, 78, 35, 53], ⟨456, true, (154817/1000000)⟩⟩, ⟨.polynomial 93, [35, 34, 23, 85, 83, 1, 60], ⟨146, true, (46479/200000)⟩⟩, ⟨.polynomial 94, [29, 68, 23, 85, 39, 72, 60], ⟨578, true, (146333/1000000)⟩⟩, ⟨.polynomial 73, [19, 75, 26, 36, 77, 12, 44], ⟨689, true, (103637/500000)⟩⟩, ⟨.polynomial 30, [89, 15, 30, 42, 38, 70, 52], ⟨79, true, (36137/200000)⟩⟩, ⟨.polynomial 31, [33, 69, 28, 71, 24, 16, 48], ⟨379, true, (136983/1000000)⟩⟩, ⟨.polynomial 98, [92, 68, 40], ⟨123, true, (134127/500000)⟩⟩, ⟨.polynomial 95, [12, 91, 85], ⟨24, true, (77379/250000)⟩⟩]
def state43 : List Endpoint := [⟨24, true, (77379/250000)⟩, ⟨123, true, (134127/500000)⟩, ⟨379, true, (136983/1000000)⟩, ⟨79, true, (36137/200000)⟩, ⟨689, true, (103637/500000)⟩, ⟨578, true, (146333/1000000)⟩, ⟨146, true, (46479/200000)⟩, ⟨456, true, (154817/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [28, 92, 8], ⟨34, true, (411113/1000000)⟩⟩, ⟨.polynomial 32, [17, 4, 77], ⟨49, true, (252311/500000)⟩⟩, ⟨.polynomial 33, [93, 23, 77], ⟨15, true, (398487/1000000)⟩⟩, ⟨.polynomial 34, [94, 6, 77], ⟨59, true, (73337/200000)⟩⟩, ⟨.polynomial 76, [26, 93, 77], ⟨18, true, (196339/500000)⟩⟩, ⟨.polynomial 77, [94, 15, 9], ⟨89, true, (150667/250000)⟩⟩, ⟨.polynomial 78, [92, 91, 13], ⟨245, true, (340817/1000000)⟩⟩, ⟨.polynomial 38, [30, 9, 81], ⟨359, true, (106279/250000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (106279/250000)⟩, ⟨245, true, (340817/1000000)⟩, ⟨89, true, (150667/250000)⟩, ⟨18, true, (196339/500000)⟩, ⟨59, true, (73337/200000)⟩, ⟨15, true, (398487/1000000)⟩, ⟨49, true, (252311/500000)⟩, ⟨34, true, (411113/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [89, 88, 25], ⟨139, true, (176151/500000)⟩⟩, ⟨.polynomial 87, [86, 85, 28], ⟨149, true, (72419/250000)⟩⟩, ⟨.polynomial 41, [30, 86, 82], ⟨489, true, (90299/250000)⟩⟩, ⟨.polynomial 79, [46, 82], ⟨248, true, (44313/250000)⟩⟩, ⟨.polynomial 45, [9], ⟨13, true, (398487/1000000)⟩⟩, ⟨.polynomial 47, [49], ⟨345, false, (279409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [83, 22, 106, 42, 11, 50, 93], ⟨156, true, (180633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 23, 107, 43, 106, 38, 93], ⟨567, true, (26457/250000)⟩⟩]
def state45 : List Endpoint := [⟨567, true, (26457/250000)⟩, ⟨156, true, (180633/500000)⟩, ⟨345, false, (279409/1000000)⟩, ⟨13, true, (398487/1000000)⟩, ⟨248, true, (44313/250000)⟩, ⟨489, true, (90299/250000)⟩, ⟨149, true, (72419/250000)⟩, ⟨139, true, (176151/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 96, 26, 44, 51, 98, 5], ⟨468, true, (174123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 97, 27, 45, 57, 56, 89], ⟨678, true, (78361/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [83, 93, 39, 109, 31, 103, 33], ⟨267, true, (113141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [84, 94, 40, 110, 18, 103, 102], ⟨347, true, (28931/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [84, 94, 23, 111, 20, 13, 57], ⟨247, true, (378219/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [84, 94, 110, 43, 24, 40, 93], ⟨679, true, (105273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [69, 4, 111, 33, 116, 55, 110], ⟨236, true, (63037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 29, 38, 109, 111, 105, 54], ⟨368, true, (11549/100000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (11549/100000)⟩, ⟨236, true, (63037/500000)⟩, ⟨679, true, (105273/1000000)⟩, ⟨247, true, (378219/1000000)⟩, ⟨347, true, (28931/125000)⟩, ⟨267, true, (113141/1000000)⟩, ⟨678, true, (78361/500000)⟩, ⟨468, true, (174123/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [83, 100, 42, 3, 83], ⟨279, false, (202003/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 98, 39, 40, 62, 15, 14], ⟨469, true, (356963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [82, 11, 107, 51, 13, 23], ⟨16, true, (841/4000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 102, 65, 50, 14, 24], ⟨17, true, (107081/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [84, 103, 66, 51, 14, 77], ⟨347, false, (453491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [84, 46, 109, 110, 65, 21], ⟨356, true, (177217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 105, 107, 108, 29, 123, 17], ⟨37, true, (443543/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [84, 50, 107, 108, 123, 4, 41], ⟨67, true, (20087/125000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (20087/125000)⟩, ⟨37, true, (443543/1000000)⟩, ⟨356, true, (177217/1000000)⟩, ⟨347, false, (453491/1000000)⟩, ⟨17, true, (107081/500000)⟩, ⟨16, true, (841/4000)⟩, ⟨469, true, (356963/1000000)⟩, ⟨279, false, (202003/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨67, true, (20087/125000)⟩, ⟨37, true, (443543/1000000)⟩, ⟨356, true, (177217/1000000)⟩, ⟨347, false, (453491/1000000)⟩, ⟨17, true, (107081/500000)⟩, ⟨469, true, (356963/1000000)⟩, ⟨279, false, (202003/500000)⟩, ⟨368, true, (11549/100000)⟩, ⟨236, true, (63037/500000)⟩, ⟨679, true, (105273/1000000)⟩, ⟨247, true, (378219/1000000)⟩, ⟨347, true, (28931/125000)⟩, ⟨267, true, (113141/1000000)⟩, ⟨678, true, (78361/500000)⟩, ⟨468, true, (174123/1000000)⟩, ⟨567, true, (26457/250000)⟩, ⟨156, true, (180633/500000)⟩, ⟨13, true, (398487/1000000)⟩, ⟨248, true, (44313/250000)⟩, ⟨489, true, (90299/250000)⟩, ⟨149, true, (72419/250000)⟩, ⟨139, true, (176151/500000)⟩, ⟨359, true, (106279/250000)⟩, ⟨245, true, (340817/1000000)⟩, ⟨89, true, (150667/250000)⟩, ⟨18, true, (196339/500000)⟩, ⟨59, true, (73337/200000)⟩, ⟨49, true, (252311/500000)⟩, ⟨24, true, (77379/250000)⟩, ⟨123, true, (134127/500000)⟩, ⟨379, true, (136983/1000000)⟩, ⟨578, true, (146333/1000000)⟩, ⟨456, true, (154817/1000000)⟩, ⟨289, true, (516117/1000000)⟩, ⟨56, true, (211323/1000000)⟩, ⟨26, true, (30879/250000)⟩, ⟨268, true, (61563/500000)⟩, ⟨179, true, (25919/250000)⟩, ⟨389, true, (47523/200000)⟩, ⟨138, true, (301487/1000000)⟩, ⟨48, true, (178809/500000)⟩, ⟨135, true, (720591/1000000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 37, 39, 41, 44, 45, 46, 51, 58, 63, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 37, 70, 71, 40, 25, 24], ⟨78, true, (41567/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [49, 38, 71, 72, 77, 40, 39], ⟨378, true, (166179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 68, 70, 33, 43, 41, 23], ⟨137, true, (185633/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 69, 71, 34, 5, 10, 77], ⟨367, true, (1349/12500)⟩⟩, ⟨.polynomial 49, [16, 13], ⟨249, true, (45329/62500)⟩⟩, ⟨.polynomial 50, [1, 20], ⟨135, true, (360299/500000)⟩⟩, ⟨.polynomial 52, [92, 89, 20], ⟨48, true, (360123/1000000)⟩⟩, ⟨.polynomial 53, [92, 11, 76], ⟨15, true, (200081/500000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (200081/500000)⟩, ⟨48, true, (360123/1000000)⟩, ⟨135, true, (360299/500000)⟩, ⟨249, true, (45329/62500)⟩, ⟨367, true, (1349/12500)⟩, ⟨137, true, (185633/500000)⟩, ⟨378, true, (166179/1000000)⟩, ⟨78, true, (41567/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 80, [16, 20, 4], ⟨237, true, (69427/200000)⟩⟩, ⟨.polynomial 89, [21, 45, 22], ⟨278, true, (392989/1000000)⟩⟩, ⟨.polynomial 2, [21, 40, 80], ⟨349, true, (461431/1000000)⟩⟩, ⟨.polynomial 57, [86, 18, 78], ⟨138, true, (30149/100000)⟩⟩, ⟨.polynomial 90, [29, 8, 13, 87, 55], ⟨36, true, (77049/500000)⟩⟩, ⟨.polynomial 7, [91, 1, 89, 7, 57], ⟨358, true, (30217/200000)⟩⟩, ⟨.polynomial 9, [90, 35, 3, 2, 58], ⟨389, true, (29799/125000)⟩⟩, ⟨.polynomial 10, [9, 89, 37, 90, 65], ⟨356, true, (88609/500000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (88609/500000)⟩, ⟨389, true, (29799/125000)⟩, ⟨358, true, (30217/200000)⟩, ⟨36, true, (77049/500000)⟩, ⟨138, true, (30149/100000)⟩, ⟨349, true, (461431/1000000)⟩, ⟨278, true, (392989/1000000)⟩, ⟨237, true, (69427/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [97, 35, 34, 36, 70], ⟨148, true, (58423/200000)⟩⟩, ⟨.polynomial 82, [104, 90, 9, 95, 68], ⟨45, true, (267431/1000000)⟩⟩, ⟨.polynomial 13, [105, 87, 103, 12, 77], ⟨357, true, (97567/500000)⟩⟩, ⟨.polynomial 62, [36, 35, 11, 94, 70], ⟨16, true, (210431/1000000)⟩⟩, ⟨.polynomial 15, [37, 89, 12, 17, 71], ⟨17, true, (215601/1000000)⟩⟩, ⟨.polynomial 91, [31, 87, 11, 91, 27], ⟨478, true, (177527/1000000)⟩⟩, ⟨.polynomial 83, [19, 92, 52, 93, 25], ⟨179, true, (104229/1000000)⟩⟩, ⟨.polynomial 17, [18, 89, 56, 93, 70], ⟨279, true, (93313/500000)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (93313/500000)⟩, ⟨179, true, (104229/1000000)⟩, ⟨478, true, (177527/1000000)⟩, ⟨17, true, (215601/1000000)⟩, ⟨16, true, (210431/1000000)⟩, ⟨357, true, (97567/500000)⟩, ⟨45, true, (267431/1000000)⟩, ⟨148, true, (58423/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 96, [99, 50, 98, 16, 45, 58, 86], ⟨169, true, (33861/200000)⟩⟩, ⟨.polynomial 19, [103, 4, 98, 26, 102, 110, 76], ⟨47, true, (116529/500000)⟩⟩, ⟨.polynomial 63, [20, 61, 18, 34, 43, 105, 88], ⟨126, true, (205019/1000000)⟩⟩, ⟨.polynomial 92, [55, 102, 107, 44, 113, 56, 71], ⟨26, true, (31481/250000)⟩⟩, ⟨.polynomial 65, [10, 103, 60, 45, 114, 22, 72], ⟨56, true, (13313/62500)⟩⟩, ⟨.polynomial 66, [115, 50, 34, 46, 56, 104, 73], ⟨69, true, (307821/1000000)⟩⟩, ⟨.polynomial 99, [110, 18, 44, 59, 48, 105, 74], ⟨268, true, (25307/200000)⟩⟩, ⟨.polynomial 67, [49, 52, 50, 60, 26, 19, 75], ⟨289, true, (524269/1000000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (524269/1000000)⟩, ⟨268, true, (25307/200000)⟩, ⟨69, true, (307821/1000000)⟩, ⟨56, true, (13313/62500)⟩, ⟨26, true, (31481/250000)⟩, ⟨126, true, (205019/1000000)⟩, ⟨47, true, (116529/500000)⟩, ⟨169, true, (33861/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨289, true, (524269/1000000)⟩, ⟨268, true, (25307/200000)⟩, ⟨69, true, (307821/1000000)⟩, ⟨56, true, (13313/62500)⟩, ⟨26, true, (31481/250000)⟩, ⟨126, true, (205019/1000000)⟩, ⟨47, true, (116529/500000)⟩, ⟨169, true, (33861/200000)⟩, ⟨279, true, (93313/500000)⟩, ⟨179, true, (104229/1000000)⟩, ⟨478, true, (177527/1000000)⟩, ⟨17, true, (215601/1000000)⟩, ⟨16, true, (210431/1000000)⟩, ⟨357, true, (97567/500000)⟩, ⟨148, true, (58423/200000)⟩, ⟨356, true, (88609/500000)⟩, ⟨389, true, (29799/125000)⟩, ⟨358, true, (30217/200000)⟩, ⟨36, true, (77049/500000)⟩, ⟨138, true, (30149/100000)⟩, ⟨349, true, (461431/1000000)⟩, ⟨237, true, (69427/200000)⟩, ⟨15, true, (200081/500000)⟩, ⟨48, true, (360123/1000000)⟩, ⟨135, true, (360299/500000)⟩, ⟨249, true, (45329/62500)⟩, ⟨137, true, (185633/500000)⟩, ⟨378, true, (166179/1000000)⟩, ⟨78, true, (41567/100000)⟩, ⟨67, true, (20087/125000)⟩, ⟨469, true, (356963/1000000)⟩, ⟨368, true, (11549/100000)⟩, ⟨567, true, (26457/250000)⟩, ⟨13, true, (398487/1000000)⟩, ⟨489, true, (90299/250000)⟩, ⟨359, true, (106279/250000)⟩, ⟨245, true, (340817/1000000)⟩, ⟨89, true, (150667/250000)⟩, ⟨49, true, (252311/500000)⟩, ⟨379, true, (136983/1000000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨139, false, (30062183001/50000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨239, false, (11503/15625)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 37, 39, 47, 49, 51, 54, 55, 56, 59, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 97, [23, 72, 34, 18, 38, 31, 54], ⟨346, true, (84373/500000)⟩⟩, ⟨.polynomial 69, [37, 73, 78, 21, 79, 36, 54], ⟨456, true, (155047/1000000)⟩⟩, ⟨.polynomial 94, [25, 68, 36, 85, 39, 72, 60], ⟨578, true, (148649/1000000)⟩⟩, ⟨.polynomial 73, [17, 75, 22, 33, 77, 10, 45], ⟨689, true, (208783/1000000)⟩⟩, ⟨.polynomial 30, [89, 13, 26, 43, 37, 70, 53], ⟨79, true, (182477/1000000)⟩⟩, ⟨.polynomial 31, [29, 69, 24, 71, 22, 14, 49], ⟨379, true, (137087/1000000)⟩⟩, ⟨.polynomial 98, [92, 68, 39], ⟨123, true, (68591/250000)⟩⟩, ⟨.polynomial 95, [11, 91, 85], ⟨24, true, (77981/250000)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (77981/250000)⟩, ⟨123, true, (68591/250000)⟩, ⟨379, true, (137087/1000000)⟩, ⟨79, true, (182477/1000000)⟩, ⟨689, true, (208783/1000000)⟩, ⟨578, true, (148649/1000000)⟩, ⟨456, true, (155047/1000000)⟩, ⟨346, true, (84373/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 74, [26, 92, 7], ⟨34, true, (103961/250000)⟩⟩, ⟨.polynomial 32, [15, 4, 77], ⟨49, true, (101707/200000)⟩⟩, ⟨.polynomial 33, [93, 21, 77], ⟨15, true, (401601/1000000)⟩⟩, ⟨.polynomial 34, [94, 6, 77], ⟨59, true, (368477/1000000)⟩⟩, ⟨.polynomial 76, [24, 93, 77], ⟨18, true, (396431/1000000)⟩⟩, ⟨.polynomial 77, [94, 15, 9], ⟨89, true, (152401/250000)⟩⟩, ⟨.polynomial 78, [92, 91, 12], ⟨245, true, (341047/1000000)⟩⟩, ⟨.polynomial 38, [28, 9, 81], ⟨359, true, (425221/1000000)⟩⟩]
def state53 : List Endpoint := [⟨359, true, (425221/1000000)⟩, ⟨245, true, (341047/1000000)⟩, ⟨89, true, (152401/250000)⟩, ⟨18, true, (396431/1000000)⟩, ⟨59, true, (368477/1000000)⟩, ⟨15, true, (401601/1000000)⟩, ⟨49, true, (101707/200000)⟩, ⟨34, true, (103961/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 39, [89, 88, 23], ⟨139, true, (71061/200000)⟩⟩, ⟨.polynomial 87, [86, 85, 26], ⟨149, true, (290229/1000000)⟩⟩, ⟨.polynomial 41, [28, 86, 82], ⟨489, true, (363527/1000000)⟩⟩, ⟨.polynomial 42, [16, 85, 83], ⟨589, true, (334649/1000000)⟩⟩, ⟨.polynomial 79, [43, 83], ⟨248, true, (89247/500000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (401601/1000000)⟩⟩, ⟨.polynomial 47, [46], ⟨345, false, (139701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 22, 107, 41, 12, 47, 94], ⟨156, true, (45301/125000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (45301/125000)⟩, ⟨345, false, (139701/500000)⟩, ⟨13, true, (401601/1000000)⟩, ⟨248, true, (89247/500000)⟩, ⟨589, true, (334649/1000000)⟩, ⟨489, true, (363527/1000000)⟩, ⟨149, true, (290229/1000000)⟩, ⟨139, true, (71061/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 96, 26, 42, 47, 98, 5], ⟨468, true, (175543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 97, 27, 43, 53, 52, 89], ⟨678, true, (158179/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [83, 93, 37, 109, 30, 103, 31], ⟨267, true, (22801/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [84, 94, 38, 110, 18, 103, 102], ⟨347, true, (116067/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [84, 94, 23, 111, 20, 13, 53], ⟨247, true, (379951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [84, 94, 110, 41, 24, 38, 93], ⟨679, true, (21113/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [70, 4, 111, 59, 116, 51, 110], ⟨236, true, (25243/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [83, 99, 39, 2, 83], ⟨279, false, (201137/500000)⟩⟩]
def state55 : List Endpoint := [⟨279, false, (201137/500000)⟩, ⟨236, true, (25243/200000)⟩, ⟨679, true, (21113/200000)⟩, ⟨247, true, (379951/1000000)⟩, ⟨347, true, (116067/500000)⟩, ⟨267, true, (22801/200000)⟩, ⟨678, true, (158179/1000000)⟩, ⟨468, true, (175543/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 97, 33, 37, 57, 14, 13], ⟨469, true, (179187/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [82, 9, 106, 48, 11, 22], ⟨16, true, (106213/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 101, 60, 47, 12, 23], ⟨17, true, (108279/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [84, 102, 61, 48, 12, 77], ⟨347, false, (226347/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [84, 43, 108, 109, 60, 20], ⟨356, true, (88617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 104, 106, 107, 28, 122, 15], ⟨37, true, (55797/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [84, 47, 106, 107, 122, 4, 40], ⟨67, true, (5071/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [85, 48, 107, 108, 62, 26, 25], ⟨78, true, (52419/125000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (52419/125000)⟩, ⟨67, true, (5071/31250)⟩, ⟨37, true, (55797/125000)⟩, ⟨356, true, (88617/500000)⟩, ⟨347, false, (226347/500000)⟩, ⟨17, true, (108279/500000)⟩, ⟨16, true, (106213/500000)⟩, ⟨469, true, (179187/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨78, true, (52419/125000)⟩, ⟨67, true, (5071/31250)⟩, ⟨37, true, (55797/125000)⟩, ⟨356, true, (88617/500000)⟩, ⟨347, false, (226347/500000)⟩, ⟨17, true, (108279/500000)⟩, ⟨469, true, (179187/500000)⟩, ⟨279, false, (201137/500000)⟩, ⟨236, true, (25243/200000)⟩, ⟨679, true, (21113/200000)⟩, ⟨247, true, (379951/1000000)⟩, ⟨347, true, (116067/500000)⟩, ⟨267, true, (22801/200000)⟩, ⟨678, true, (158179/1000000)⟩, ⟨468, true, (175543/1000000)⟩, ⟨156, true, (45301/125000)⟩, ⟨13, true, (401601/1000000)⟩, ⟨248, true, (89247/500000)⟩, ⟨589, true, (334649/1000000)⟩, ⟨489, true, (363527/1000000)⟩, ⟨149, true, (290229/1000000)⟩, ⟨139, true, (71061/200000)⟩, ⟨245, true, (341047/1000000)⟩, ⟨89, true, (152401/250000)⟩, ⟨59, true, (368477/1000000)⟩, ⟨49, true, (101707/200000)⟩, ⟨24, true, (77981/250000)⟩, ⟨123, true, (68591/250000)⟩, ⟨379, true, (137087/1000000)⟩, ⟨578, true, (148649/1000000)⟩, ⟨456, true, (155047/1000000)⟩, ⟨289, true, (524269/1000000)⟩, ⟨268, true, (25307/200000)⟩, ⟨56, true, (13313/62500)⟩, ⟨26, true, (31481/250000)⟩, ⟨179, true, (104229/1000000)⟩, ⟨357, true, (97567/500000)⟩, ⟨389, true, (29799/125000)⟩, ⟨358, true, (30217/200000)⟩, ⟨138, true, (30149/100000)⟩, ⟨135, true, (360299/500000)⟩, ⟨368, true, (11549/100000)⟩, ⟨567, true, (26457/250000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 32, 33, 34, 37, 38, 40, 41, 43, 44, 49, 53, 56, 57, 59, 64, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [49, 35, 69, 70, 75, 39, 37], ⟨378, true, (166341/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 66, 68, 30, 41, 40, 22], ⟨137, true, (372117/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 67, 69, 31, 5, 43, 75], ⟨367, true, (53961/500000)⟩⟩, ⟨.polynomial 49, [15, 12], ⟨249, true, (36321/50000)⟩⟩, ⟨.polynomial 50, [1, 46], ⟨135, true, (3603/5000)⟩⟩, ⟨.polynomial 52, [90, 87, 19], ⟨48, true, (361543/1000000)⟩⟩, ⟨.polynomial 53, [90, 11, 74], ⟨15, true, (201279/500000)⟩⟩, ⟨.polynomial 80, [15, 19, 4], ⟨237, true, (174071/500000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (174071/500000)⟩, ⟨15, true, (201279/500000)⟩, ⟨48, true, (361543/1000000)⟩, ⟨135, true, (3603/5000)⟩, ⟨249, true, (36321/50000)⟩, ⟨367, true, (53961/500000)⟩, ⟨137, true, (372117/1000000)⟩, ⟨378, true, (166341/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 89, [20, 40, 21], ⟨278, true, (398719/1000000)⟩⟩, ⟨.polynomial 2, [20, 37, 78], ⟨349, true, (462221/1000000)⟩⟩, ⟨.polynomial 90, [26, 7, 12, 84, 54], ⟨36, true, (38799/250000)⟩⟩, ⟨.polynomial 9, [86, 32, 1, 50, 56], ⟨389, true, (23911/100000)⟩⟩, ⟨.polynomial 12, [92, 31, 29, 32, 66], ⟨148, true, (58829/200000)⟩⟩, ⟨.polynomial 82, [99, 85, 6, 90, 64], ⟨45, true, (133909/500000)⟩⟩, ⟨.polynomial 62, [30, 29, 7, 88, 65], ⟨16, true, (212529/1000000)⟩⟩, ⟨.polynomial 15, [31, 83, 8, 13, 66], ⟨17, true, (217369/1000000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (217369/1000000)⟩, ⟨16, true, (212529/1000000)⟩, ⟨45, true, (133909/500000)⟩, ⟨148, true, (58829/200000)⟩, ⟨389, true, (23911/100000)⟩, ⟨36, true, (38799/250000)⟩, ⟨349, true, (462221/1000000)⟩, ⟨278, true, (398719/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 91, [26, 81, 7, 85, 23], ⟨478, true, (180017/1000000)⟩⟩, ⟨.polynomial 83, [15, 86, 45, 87, 21], ⟨179, true, (104609/1000000)⟩⟩, ⟨.polynomial 17, [14, 83, 49, 87, 66], ⟨279, true, (7521/40000)⟩⟩, ⟨.polynomial 96, [93, 43, 92, 12, 40, 52, 80], ⟨169, true, (17119/100000)⟩⟩, ⟨.polynomial 19, [97, 4, 92, 22, 96, 104, 71], ⟨47, true, (234261/1000000)⟩⟩, ⟨.polynomial 63, [16, 55, 14, 29, 37, 99, 82], ⟨126, true, (207787/1000000)⟩⟩, ⟨.polynomial 92, [48, 96, 101, 38, 107, 49, 67], ⟨26, true, (5097/40000)⟩⟩, ⟨.polynomial 65, [9, 97, 53, 39, 108, 18, 68], ⟨56, true, (42771/200000)⟩⟩]
def state59 : List Endpoint := [⟨56, true, (42771/200000)⟩, ⟨26, true, (5097/40000)⟩, ⟨126, true, (207787/1000000)⟩, ⟨47, true, (234261/1000000)⟩, ⟨169, true, (17119/100000)⟩, ⟨279, true, (7521/40000)⟩, ⟨179, true, (104609/1000000)⟩, ⟨478, true, (180017/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [109, 45, 30, 40, 49, 98, 69], ⟨69, true, (972/3125)⟩⟩, ⟨.polynomial 99, [104, 64, 39, 52, 42, 99, 70], ⟨268, true, (128711/1000000)⟩⟩, ⟨.polynomial 67, [43, 47, 45, 53, 22, 65, 71], ⟨289, true, (530051/1000000)⟩⟩, ⟨.polynomial 97, [21, 100, 46, 16, 52, 68, 82], ⟨346, true, (85141/500000)⟩⟩, ⟨.polynomial 94, [22, 95, 47, 112, 51, 99, 87], ⟨578, true, (18731/125000)⟩⟩, ⟨.polynomial 73, [16, 102, 68, 35, 104, 9, 74], ⟨689, true, (104939/500000)⟩⟩, ⟨.polynomial 30, [116, 12, 23, 58, 46, 97, 81], ⟨79, true, (183519/1000000)⟩⟩, ⟨.polynomial 31, [26, 96, 70, 98, 69, 13, 78], ⟨379, true, (137159/1000000)⟩⟩]
def state60 : List Endpoint := [⟨379, true, (137159/1000000)⟩, ⟨79, true, (183519/1000000)⟩, ⟨689, true, (104939/500000)⟩, ⟨578, true, (18731/125000)⟩, ⟨346, true, (85141/500000)⟩, ⟨289, true, (530051/1000000)⟩, ⟨268, true, (128711/1000000)⟩, ⟨69, true, (972/3125)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨379, true, (137159/1000000)⟩, ⟨79, true, (183519/1000000)⟩, ⟨689, true, (104939/500000)⟩, ⟨578, true, (18731/125000)⟩, ⟨346, true, (85141/500000)⟩, ⟨289, true, (530051/1000000)⟩, ⟨268, true, (128711/1000000)⟩, ⟨69, true, (972/3125)⟩, ⟨56, true, (42771/200000)⟩, ⟨26, true, (5097/40000)⟩, ⟨126, true, (207787/1000000)⟩, ⟨47, true, (234261/1000000)⟩, ⟨169, true, (17119/100000)⟩, ⟨279, true, (7521/40000)⟩, ⟨179, true, (104609/1000000)⟩, ⟨478, true, (180017/1000000)⟩, ⟨17, true, (217369/1000000)⟩, ⟨16, true, (212529/1000000)⟩, ⟨389, true, (23911/100000)⟩, ⟨36, true, (38799/250000)⟩, ⟨237, true, (174071/500000)⟩, ⟨48, true, (361543/1000000)⟩, ⟨135, true, (3603/5000)⟩, ⟨249, true, (36321/50000)⟩, ⟨137, true, (372117/1000000)⟩, ⟨378, true, (166341/1000000)⟩, ⟨78, true, (52419/125000)⟩, ⟨67, true, (5071/31250)⟩, ⟨356, true, (88617/500000)⟩, ⟨13, true, (401601/1000000)⟩, ⟨589, true, (334649/1000000)⟩, ⟨489, true, (363527/1000000)⟩, ⟨245, true, (341047/1000000)⟩, ⟨357, true, (97567/500000)⟩, ⟨138, true, (30149/100000)⟩, ⟨368, true, (11549/100000)⟩, ⟨567, true, (26457/250000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨145, false, (247682250893/500000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨89, false, (873677/1000000)⟩, ⟨18, false, (37267/50000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 26, 27, 28, 30, 31, 32, 33, 35, 48, 50, 51, 54, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 100, [32, 2, 72, 31, 73, 30, 46], ⟨456, true, (155969/1000000)⟩⟩, ⟨.polynomial 98, [82, 58, 30], ⟨123, true, (138739/500000)⟩⟩, ⟨.polynomial 95, [11, 81, 75], ⟨24, true, (12537/40000)⟩⟩, ⟨.polynomial 74, [22, 82, 7], ⟨34, true, (209239/500000)⟩⟩, ⟨.polynomial 32, [15, 5, 67], ⟨49, true, (25539/50000)⟩⟩, ⟨.polynomial 33, [83, 21, 67], ⟨15, true, (403369/1000000)⟩⟩, ⟨.polynomial 34, [84, 7, 67], ⟨59, true, (369519/1000000)⟩⟩, ⟨.polynomial 76, [24, 83, 67], ⟨18, true, (398529/1000000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (398529/1000000)⟩, ⟨59, true, (369519/1000000)⟩, ⟨15, true, (403369/1000000)⟩, ⟨49, true, (25539/50000)⟩, ⟨34, true, (209239/500000)⟩, ⟨24, true, (12537/40000)⟩, ⟨123, true, (138739/500000)⟩, ⟨456, true, (155969/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 77, [84, 15, 10], ⟨89, true, (306959/500000)⟩⟩, ⟨.polynomial 78, [82, 81, 8], ⟨245, true, (341969/1000000)⟩⟩, ⟨.polynomial 39, [78, 77, 22], ⟨139, true, (35719/100000)⟩⟩, ⟨.polynomial 87, [75, 74, 25], ⟨149, true, (290609/1000000)⟩⟩, ⟨.polynomial 41, [27, 75, 71], ⟨489, true, (366017/1000000)⟩⟩, ⟨.polynomial 42, [16, 74, 72], ⟨589, true, (41981/125000)⟩⟩, ⟨.polynomial 79, [35, 72], ⟨248, true, (89599/500000)⟩⟩, ⟨.polynomial 45, [9], ⟨13, true, (403369/1000000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (403369/1000000)⟩, ⟨248, true, (89599/500000)⟩, ⟨589, true, (41981/125000)⟩, ⟨489, true, (366017/1000000)⟩, ⟨149, true, (290609/1000000)⟩, ⟨139, true, (35719/100000)⟩, ⟨245, true, (341969/1000000)⟩, ⟨89, true, (306959/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 47, [38], ⟨345, false, (1397/5000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [73, 21, 96, 36, 11, 39, 83], ⟨156, true, (363069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 85, 25, 37, 39, 87, 5], ⟨468, true, (35311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 86, 26, 38, 45, 44, 78], ⟨678, true, (79479/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [72, 82, 36, 98, 29, 92, 30], ⟨267, true, (1791/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [73, 83, 37, 99, 17, 92, 91], ⟨347, true, (58129/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 83, 23, 100, 19, 12, 45], ⟨247, true, (95321/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [73, 83, 99, 40, 24, 37, 82], ⟨679, true, (105743/1000000)⟩⟩]
def state63 : List Endpoint := [⟨679, true, (105743/1000000)⟩, ⟨247, true, (95321/250000)⟩, ⟨347, true, (58129/250000)⟩, ⟨267, true, (1791/15625)⟩, ⟨678, true, (79479/500000)⟩, ⟨468, true, (35311/200000)⟩, ⟨156, true, (363069/1000000)⟩, ⟨345, false, (1397/5000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [61, 4, 100, 51, 105, 44, 99], ⟨236, true, (126347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [73, 88, 38, 2, 73], ⟨279, false, (400941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [73, 86, 32, 36, 49, 14, 13], ⟨469, true, (35963/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [72, 9, 95, 55, 11, 21], ⟨16, true, (213671/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [73, 90, 52, 61, 12, 22], ⟨17, true, (21791/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [74, 91, 53, 62, 12, 68], ⟨347, false, (14133/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [74, 92, 94, 95, 26, 110, 14], ⟨37, true, (17919/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 45, 94, 95, 110, 3, 38], ⟨67, true, (163197/1000000)⟩⟩]
def state64 : List Endpoint := [⟨67, true, (163197/1000000)⟩, ⟨37, true, (17919/40000)⟩, ⟨347, false, (14133/31250)⟩, ⟨17, true, (21791/100000)⟩, ⟨16, true, (213671/1000000)⟩, ⟨469, true, (35963/100000)⟩, ⟨279, false, (400941/1000000)⟩, ⟨236, true, (126347/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 46, 95, 96, 53, 24, 23], ⟨78, true, (52689/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [76, 47, 96, 97, 102, 67, 51], ⟨378, true, (16649/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [76, 93, 97, 49, 38, 69, 101], ⟨367, true, (107999/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [75, 94, 96, 38, 57, 69, 24], ⟨137, true, (372639/1000000)⟩⟩, ⟨.polynomial 49, [15, 12], ⟨249, true, (727217/1000000)⟩⟩, ⟨.polynomial 50, [2, 73], ⟨135, true, (720677/1000000)⟩⟩, ⟨.polynomial 52, [117, 114, 19], ⟨48, true, (72511/200000)⟩⟩, ⟨.polynomial 53, [117, 10, 101], ⟨15, true, (40391/100000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (40391/100000)⟩, ⟨48, true, (72511/200000)⟩, ⟨135, true, (720677/1000000)⟩, ⟨249, true, (727217/1000000)⟩, ⟨137, true, (372639/1000000)⟩, ⟨367, true, (107999/1000000)⟩, ⟨378, true, (16649/100000)⟩, ⟨78, true, (52689/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨15, true, (40391/100000)⟩, ⟨48, true, (72511/200000)⟩, ⟨135, true, (720677/1000000)⟩, ⟨249, true, (727217/1000000)⟩, ⟨137, true, (372639/1000000)⟩, ⟨367, true, (107999/1000000)⟩, ⟨378, true, (16649/100000)⟩, ⟨78, true, (52689/125000)⟩, ⟨67, true, (163197/1000000)⟩, ⟨37, true, (17919/40000)⟩, ⟨347, false, (14133/31250)⟩, ⟨469, true, (35963/100000)⟩, ⟨279, false, (400941/1000000)⟩, ⟨236, true, (126347/1000000)⟩, ⟨247, true, (95321/250000)⟩, ⟨347, true, (58129/250000)⟩, ⟨267, true, (1791/15625)⟩, ⟨678, true, (79479/500000)⟩, ⟨468, true, (35311/200000)⟩, ⟨156, true, (363069/1000000)⟩, ⟨13, true, (403369/1000000)⟩, ⟨248, true, (89599/500000)⟩, ⟨589, true, (41981/125000)⟩, ⟨489, true, (366017/1000000)⟩, ⟨149, true, (290609/1000000)⟩, ⟨139, true, (35719/100000)⟩, ⟨245, true, (341969/1000000)⟩, ⟨89, true, (306959/500000)⟩, ⟨59, true, (369519/1000000)⟩, ⟨49, true, (25539/50000)⟩, ⟨24, true, (12537/40000)⟩, ⟨123, true, (138739/500000)⟩, ⟨456, true, (155969/1000000)⟩, ⟨379, true, (137159/1000000)⟩, ⟨289, true, (530051/1000000)⟩, ⟨268, true, (128711/1000000)⟩, ⟨56, true, (42771/200000)⟩, ⟨26, true, (5097/40000)⟩, ⟨138, true, (30149/100000)⟩, ⟨368, true, (11549/100000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨89, false, (873677/1000000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252317749107/500000000000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 40, 45, 46, 48, 49, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 80, [13, 16, 5], ⟨237, true, (34897/100000)⟩⟩, ⟨.polynomial 89, [17, 36, 18], ⟨278, true, (402293/1000000)⟩⟩, ⟨.polynomial 2, [17, 35, 66], ⟨349, true, (18507/40000)⟩⟩, ⟨.polynomial 90, [23, 8, 12, 72, 44], ⟨36, true, (77937/500000)⟩⟩, ⟨.polynomial 7, [76, 42, 74, 6, 46], ⟨358, true, (30219/200000)⟩⟩, ⟨.polynomial 9, [75, 30, 2, 43, 47], ⟨389, true, (239543/1000000)⟩⟩, ⟨.polynomial 12, [81, 29, 27, 30, 56], ⟨148, true, (148033/500000)⟩⟩, ⟨.polynomial 82, [88, 74, 7, 79, 54], ⟨45, true, (67009/250000)⟩⟩]
def state66 : List Endpoint := [⟨45, true, (67009/250000)⟩, ⟨148, true, (148033/500000)⟩, ⟨389, true, (239543/1000000)⟩, ⟨358, true, (30219/200000)⟩, ⟨36, true, (77937/500000)⟩, ⟨349, true, (18507/40000)⟩, ⟨278, true, (402293/1000000)⟩, ⟨237, true, (34897/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 13, [89, 71, 87, 10, 61], ⟨357, true, (39029/200000)⟩⟩, ⟨.polynomial 62, [29, 28, 9, 78, 56], ⟨16, true, (213729/1000000)⟩⟩, ⟨.polynomial 15, [30, 73, 10, 14, 57], ⟨17, true, (218389/1000000)⟩⟩, ⟨.polynomial 91, [25, 71, 9, 75, 23], ⟨478, true, (90877/500000)⟩⟩, ⟨.polynomial 83, [16, 76, 45, 77, 22], ⟨179, true, (1638/15625)⟩⟩, ⟨.polynomial 17, [16, 73, 47, 77, 58], ⟨279, true, (94507/500000)⟩⟩, ⟨.polynomial 96, [83, 42, 82, 14, 39, 50, 70], ⟨169, true, (86133/500000)⟩⟩, ⟨.polynomial 19, [87, 4, 82, 24, 86, 94, 62], ⟨47, true, (3671/15625)⟩⟩]
def state67 : List Endpoint := [⟨47, true, (3671/15625)⟩, ⟨169, true, (86133/500000)⟩, ⟨279, true, (94507/500000)⟩, ⟨179, true, (1638/15625)⟩, ⟨478, true, (90877/500000)⟩, ⟨17, true, (218389/1000000)⟩, ⟨16, true, (213729/1000000)⟩, ⟨357, true, (39029/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [18, 53, 16, 29, 36, 89, 72], ⟨126, true, (104753/500000)⟩⟩, ⟨.polynomial 92, [47, 86, 91, 37, 97, 48, 59], ⟨26, true, (16031/125000)⟩⟩, ⟨.polynomial 65, [10, 87, 50, 38, 98, 20, 60], ⟨56, true, (214789/1000000)⟩⟩, ⟨.polynomial 66, [99, 44, 30, 39, 48, 88, 61], ⟨69, true, (62631/200000)⟩⟩, ⟨.polynomial 99, [94, 58, 38, 51, 41, 89, 62], ⟨268, true, (2599/20000)⟩⟩, ⟨.polynomial 67, [42, 46, 44, 52, 24, 59, 63], ⟨289, true, (16679/31250)⟩⟩, ⟨.polynomial 97, [23, 90, 45, 18, 51, 61, 73], ⟨346, true, (171413/1000000)⟩⟩, ⟨.polynomial 93, [43, 34, 48, 103, 101, 0, 78], ⟨146, true, (60243/250000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (60243/250000)⟩, ⟨346, true, (171413/1000000)⟩, ⟨289, true, (16679/31250)⟩, ⟨268, true, (2599/20000)⟩, ⟨69, true, (62631/200000)⟩, ⟨56, true, (214789/1000000)⟩, ⟨26, true, (16031/125000)⟩, ⟨126, true, (104753/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 94, [25, 86, 47, 103, 51, 90, 78], ⟨578, true, (75363/500000)⟩⟩, ⟨.polynomial 73, [18, 93, 63, 36, 95, 10, 67], ⟨689, true, (21079/100000)⟩⟩, ⟨.polynomial 30, [107, 13, 26, 59, 46, 88, 73], ⟨79, true, (184121/1000000)⟩⟩, ⟨.polynomial 31, [29, 87, 65, 89, 22, 14, 71], ⟨379, true, (137211/1000000)⟩⟩, ⟨.polynomial 100, [54, 2, 101, 51, 102, 50, 76], ⟨456, true, (156939/1000000)⟩⟩, ⟨.polynomial 98, [111, 87, 49], ⟨123, true, (139623/500000)⟩⟩, ⟨.polynomial 95, [12, 110, 104], ⟨24, true, (39281/125000)⟩⟩, ⟨.polynomial 74, [27, 111, 8], ⟨34, true, (420287/1000000)⟩⟩]
def state69 : List Endpoint := [⟨34, true, (420287/1000000)⟩, ⟨24, true, (39281/125000)⟩, ⟨123, true, (139623/500000)⟩, ⟨456, true, (156939/1000000)⟩, ⟨379, true, (137211/1000000)⟩, ⟨79, true, (184121/1000000)⟩, ⟨689, true, (21079/100000)⟩, ⟨578, true, (75363/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨34, true, (420287/1000000)⟩, ⟨24, true, (39281/125000)⟩, ⟨123, true, (139623/500000)⟩, ⟨456, true, (156939/1000000)⟩, ⟨379, true, (137211/1000000)⟩, ⟨79, true, (184121/1000000)⟩, ⟨689, true, (21079/100000)⟩, ⟨578, true, (75363/500000)⟩, ⟨146, true, (60243/250000)⟩, ⟨346, true, (171413/1000000)⟩, ⟨289, true, (16679/31250)⟩, ⟨268, true, (2599/20000)⟩, ⟨69, true, (62631/200000)⟩, ⟨56, true, (214789/1000000)⟩, ⟨26, true, (16031/125000)⟩, ⟨126, true, (104753/500000)⟩, ⟨47, true, (3671/15625)⟩, ⟨169, true, (86133/500000)⟩, ⟨279, true, (94507/500000)⟩, ⟨179, true, (1638/15625)⟩, ⟨478, true, (90877/500000)⟩, ⟨17, true, (218389/1000000)⟩, ⟨16, true, (213729/1000000)⟩, ⟨357, true, (39029/200000)⟩, ⟨389, true, (239543/1000000)⟩, ⟨36, true, (77937/500000)⟩, ⟨237, true, (34897/100000)⟩, ⟨48, true, (72511/200000)⟩, ⟨135, true, (720677/1000000)⟩, ⟨249, true, (727217/1000000)⟩, ⟨137, true, (372639/1000000)⟩, ⟨378, true, (16649/100000)⟩, ⟨78, true, (52689/125000)⟩, ⟨67, true, (163197/1000000)⟩, ⟨138, true, (30149/100000)⟩, ⟨368, true, (11549/100000)⟩, ⟨78, false, (355771/500000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨149, false, (224368742097/500000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨89, false, (873677/1000000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 31, 33, 34, 35, 36, 38, 39, 40, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 32, [16, 5, 60], ⟨49, true, (102413/200000)⟩⟩, ⟨.polynomial 33, [74, 22, 60], ⟨15, true, (404389/1000000)⟩⟩, ⟨.polynomial 34, [75, 7, 60], ⟨59, true, (370121/1000000)⟩⟩, ⟨.polynomial 76, [25, 75, 60], ⟨18, true, (399729/1000000)⟩⟩, ⟨.polynomial 77, [76, 16, 10], ⟨89, true, (123389/200000)⟩⟩, ⟨.polynomial 78, [74, 73, 8], ⟨245, true, (342939/1000000)⟩⟩, ⟨.polynomial 101, [15, 71, 14], ⟨134, true, (101077/200000)⟩⟩, ⟨.polynomial 39, [72, 71, 24], ⟨139, true, (179133/500000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (179133/500000)⟩, ⟨134, true, (101077/200000)⟩, ⟨245, true, (342939/1000000)⟩, ⟨89, true, (123389/200000)⟩, ⟨18, true, (399729/1000000)⟩, ⟨59, true, (370121/1000000)⟩, ⟨15, true, (404389/1000000)⟩, ⟨49, true, (102413/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 87, [69, 68, 27], ⟨149, true, (18177/62500)⟩⟩, ⟨.polynomial 41, [29, 69, 65], ⟨489, true, (183877/500000)⟩⟩, ⟨.polynomial 42, [17, 68, 66], ⟨589, true, (168363/500000)⟩⟩, ⟨.polynomial 79, [38, 66], ⟨248, true, (179699/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨13, true, (404389/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨145, false, (98923/200000)⟩⟩, ⟨.polynomial 47, [42], ⟨345, false, (279323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 24, 89, 40, 88, 38, 77], ⟨567, true, (105829/1000000)⟩⟩]
def state71 : List Endpoint := [⟨567, true, (105829/1000000)⟩, ⟨345, false, (279323/1000000)⟩, ⟨145, false, (98923/200000)⟩, ⟨13, true, (404389/1000000)⟩, ⟨248, true, (179699/1000000)⟩, ⟨589, true, (168363/500000)⟩, ⟨489, true, (183877/500000)⟩, ⟨149, true, (18177/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [67, 80, 28, 41, 43, 82, 6], ⟨468, true, (177237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 81, 29, 42, 49, 48, 73], ⟨678, true, (79729/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [67, 77, 39, 91, 32, 86, 33], ⟨267, true, (7187/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 77, 24, 92, 20, 13, 48], ⟨247, true, (95543/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 2, 92, 53, 96, 46, 91], ⟨236, true, (25291/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [67, 81, 39, 1, 67], ⟨279, false, (400053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 79, 33, 37, 51, 13, 12], ⟨469, true, (360467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 80, 34, 38, 41, 42, 79], ⟨679, true, (52927/500000)⟩⟩]
def state72 : List Endpoint := [⟨679, true, (52927/500000)⟩, ⟨469, true, (360467/1000000)⟩, ⟨279, false, (400053/1000000)⟩, ⟨236, true, (25291/200000)⟩, ⟨247, true, (95543/250000)⟩, ⟨267, true, (7187/62500)⟩, ⟨678, true, (79729/500000)⟩, ⟨468, true, (177237/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [67, 83, 54, 47, 11, 22], ⟨17, true, (109353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [68, 84, 55, 48, 10, 63], ⟨347, false, (90391/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 85, 87, 88, 26, 101, 13], ⟨37, true, (449019/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 46, 87, 88, 54, 23, 22], ⟨78, true, (422981/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [70, 47, 88, 89, 94, 62, 52], ⟨378, true, (166579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 85, 89, 49, 38, 64, 93], ⟨367, true, (108169/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 86, 88, 37, 58, 64, 22], ⟨137, true, (46621/125000)⟩⟩, ⟨.polynomial 49, [12, 7], ⟨249, true, (45481/62500)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (45481/62500)⟩, ⟨137, true, (46621/125000)⟩, ⟨367, true, (108169/1000000)⟩, ⟨378, true, (166579/1000000)⟩, ⟨78, true, (422981/1000000)⟩, ⟨37, true, (449019/1000000)⟩, ⟨347, false, (90391/200000)⟩, ⟨17, true, (109353/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨249, true, (45481/62500)⟩, ⟨137, true, (46621/125000)⟩, ⟨367, true, (108169/1000000)⟩, ⟨378, true, (166579/1000000)⟩, ⟨78, true, (422981/1000000)⟩, ⟨37, true, (449019/1000000)⟩, ⟨347, false, (90391/200000)⟩, ⟨17, true, (109353/500000)⟩, ⟨469, true, (360467/1000000)⟩, ⟨279, false, (400053/1000000)⟩, ⟨236, true, (25291/200000)⟩, ⟨247, true, (95543/250000)⟩, ⟨267, true, (7187/62500)⟩, ⟨678, true, (79729/500000)⟩, ⟨468, true, (177237/1000000)⟩, ⟨567, true, (105829/1000000)⟩, ⟨13, true, (404389/1000000)⟩, ⟨248, true, (179699/1000000)⟩, ⟨589, true, (168363/500000)⟩, ⟨489, true, (183877/500000)⟩, ⟨149, true, (18177/62500)⟩, ⟨139, true, (179133/500000)⟩, ⟨245, true, (342939/1000000)⟩, ⟨89, true, (123389/200000)⟩, ⟨59, true, (370121/1000000)⟩, ⟨49, true, (102413/200000)⟩, ⟨24, true, (39281/125000)⟩, ⟨123, true, (139623/500000)⟩, ⟨379, true, (137211/1000000)⟩, ⟨289, true, (16679/31250)⟩, ⟨268, true, (2599/20000)⟩, ⟨56, true, (214789/1000000)⟩, ⟨26, true, (16031/125000)⟩, ⟨138, true, (30149/100000)⟩, ⟨368, true, (11549/100000)⟩, ⟨137, false, (109351/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨289, false, (35009/40000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨89, false, (873677/1000000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨49, false, (16566640363/20000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨35, false, (860967/1000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨12, false, (21712238671/100000000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (565679178073/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9779/15625)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 36, 42, 43, 45, 46, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 50, [2, 15], ⟨135, true, (45053/62500)⟩⟩, ⟨.polynomial 52, [72, 70, 15], ⟨48, true, (363237/1000000)⟩⟩, ⟨.polynomial 53, [72, 9, 58], ⟨15, true, (202353/500000)⟩⟩, ⟨.polynomial 89, [15, 33, 16], ⟨278, true, (1011/2500)⟩⟩, ⟨.polynomial 90, [20, 6, 9, 66, 39], ⟨36, true, (156379/1000000)⟩⟩, ⟨.polynomial 7, [69, 38, 68, 4, 41], ⟨358, true, (151117/1000000)⟩⟩, ⟨.polynomial 12, [73, 25, 23, 26, 49], ⟨148, true, (297401/1000000)⟩⟩, ⟨.polynomial 13, [79, 63, 77, 6, 53], ⟨357, true, (19517/100000)⟩⟩]
def state74 : List Endpoint := [⟨357, true, (19517/100000)⟩, ⟨148, true, (297401/1000000)⟩, ⟨358, true, (151117/1000000)⟩, ⟨36, true, (156379/1000000)⟩, ⟨278, true, (1011/2500)⟩, ⟨15, true, (202353/500000)⟩, ⟨48, true, (363237/1000000)⟩, ⟨135, true, (45053/62500)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 15, [24, 64, 5, 9, 48], ⟨17, true, (109499/500000)⟩⟩, ⟨.polynomial 91, [20, 62, 5, 66, 18], ⟨478, true, (182853/1000000)⟩⟩, ⟨.polynomial 83, [11, 67, 38, 68, 16], ⟨179, true, (5249/50000)⟩⟩, ⟨.polynomial 17, [11, 64, 40, 68, 50], ⟨279, true, (189639/1000000)⟩⟩, ⟨.polynomial 96, [74, 36, 73, 9, 33, 43, 61], ⟨169, true, (173073/1000000)⟩⟩, ⟨.polynomial 63, [12, 45, 10, 23, 29, 78, 62], ⟨126, true, (105249/500000)⟩⟩, ⟨.polynomial 92, [40, 76, 80, 30, 85, 41, 50], ⟨26, true, (64357/500000)⟩⟩, ⟨.polynomial 66, [86, 36, 23, 31, 40, 77, 51], ⟨69, true, (314437/1000000)⟩⟩]
def state75 : List Endpoint := [⟨69, true, (314437/1000000)⟩, ⟨26, true, (64357/500000)⟩, ⟨126, true, (105249/500000)⟩, ⟨169, true, (173073/1000000)⟩, ⟨279, true, (189639/1000000)⟩, ⟨179, true, (5249/50000)⟩, ⟨478, true, (182853/1000000)⟩, ⟨17, true, (109499/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 99, [82, 49, 30, 43, 33, 78, 52], ⟨268, true, (130711/1000000)⟩⟩, ⟨.polynomial 97, [15, 78, 36, 12, 42, 51, 61], ⟨346, true, (86089/500000)⟩⟩, ⟨.polynomial 94, [16, 73, 37, 88, 41, 77, 65], ⟨578, true, (151337/1000000)⟩⟩, ⟨.polynomial 73, [12, 80, 52, 27, 82, 6, 55], ⟨689, true, (26427/125000)⟩⟩, ⟨.polynomial 30, [92, 9, 17, 48, 36, 75, 60], ⟨79, true, (18449/100000)⟩⟩, ⟨.polynomial 31, [20, 74, 54, 76, 15, 10, 59], ⟨379, true, (137261/1000000)⟩⟩, ⟨.polynomial 100, [44, 2, 87, 41, 88, 40, 63], ⟨456, true, (31539/200000)⟩⟩, ⟨.polynomial 98, [96, 74, 39], ⟨123, true, (140133/500000)⟩⟩]
def state76 : List Endpoint := [⟨123, true, (140133/500000)⟩, ⟨456, true, (31539/200000)⟩, ⟨379, true, (137261/1000000)⟩, ⟨79, true, (18449/100000)⟩, ⟨689, true, (26427/125000)⟩, ⟨578, true, (151337/1000000)⟩, ⟨346, true, (86089/500000)⟩, ⟨268, true, (130711/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨123, true, (140133/500000)⟩, ⟨456, true, (31539/200000)⟩, ⟨379, true, (137261/1000000)⟩, ⟨79, true, (18449/100000)⟩, ⟨578, true, (151337/1000000)⟩, ⟨346, true, (86089/500000)⟩, ⟨268, true, (130711/1000000)⟩, ⟨69, true, (314437/1000000)⟩, ⟨26, true, (64357/500000)⟩, ⟨126, true, (105249/500000)⟩, ⟨169, true, (173073/1000000)⟩, ⟨279, true, (189639/1000000)⟩, ⟨179, true, (5249/50000)⟩, ⟨478, true, (182853/1000000)⟩, ⟨17, true, (109499/500000)⟩, ⟨357, true, (19517/100000)⟩, ⟨36, true, (156379/1000000)⟩, ⟨48, true, (363237/1000000)⟩, ⟨135, true, (45053/62500)⟩, ⟨249, true, (45481/62500)⟩, ⟨137, true, (46621/125000)⟩, ⟨378, true, (166579/1000000)⟩, ⟨78, true, (422981/1000000)⟩, ⟨138, true, (30149/100000)⟩, ⟨368, true, (11549/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (2598155719/3906250000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨128, false, (32569097817/40000000000)⟩, ⟨249, false, (35009/40000)⟩, ⟨59, false, (10049906531/15625000000)⟩, ⟨15, false, (32085657189/50000000000)⟩, ⟨39, false, (201500207737/250000000000)⟩, ⟨34, false, (46276034309/62500000000)⟩, ⟨24, false, (64494010351/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 24, 25, 27, 28, 57, 58, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 95, [8, 54, 50], ⟨24, true, (157357/500000)⟩⟩, ⟨.polynomial 33, [54, 15, 41], ⟨15, true, (202499/500000)⟩⟩, ⟨.polynomial 78, [52, 51, 3], ⟨245, true, (68739/200000)⟩⟩, ⟨.polynomial 39, [49, 48, 13], ⟨139, true, (359073/1000000)⟩⟩, ⟨.polynomial 41, [17, 45, 41], ⟨489, true, (368853/1000000)⟩⟩, ⟨.polynomial 79, [22, 41], ⟨248, true, (180037/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨13, true, (202499/500000)⟩⟩, ⟨.polynomial 47, [25], ⟨345, false, (17447/62500)⟩⟩]
def state77 : List Endpoint := [⟨345, false, (17447/62500)⟩, ⟨13, true, (202499/500000)⟩, ⟨248, true, (180037/1000000)⟩, ⟨489, true, (368853/1000000)⟩, ⟨139, true, (359073/1000000)⟩, ⟨245, true, (68739/200000)⟩, ⟨15, true, (202499/500000)⟩, ⟨24, true, (157357/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [43, 13, 62, 24, 61, 23, 51], ⟨567, true, (105833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [43, 54, 16, 25, 26, 56, 4], ⟨468, true, (177701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [44, 55, 17, 26, 32, 31, 47], ⟨678, true, (159779/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [44, 51, 25, 64, 19, 60, 20], ⟨267, true, (28801/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [44, 51, 15, 65, 11, 9, 31], ⟨247, true, (19137/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [44, 54, 24, 0, 44], ⟨279, false, (79897/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [44, 52, 20, 23, 25, 26, 51], ⟨679, true, (105961/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [44, 55, 35, 30, 8, 13], ⟨17, true, (21919/100000)⟩⟩]
def state78 : List Endpoint := [⟨17, true, (21919/100000)⟩, ⟨679, true, (105961/1000000)⟩, ⟨279, false, (79897/200000)⟩, ⟨247, true, (19137/50000)⟩, ⟨267, true, (28801/250000)⟩, ⟨678, true, (159779/1000000)⟩, ⟨468, true, (177701/1000000)⟩, ⟨567, true, (105833/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [45, 56, 36, 31, 8, 41], ⟨347, false, (7058/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 54, 58, 30, 22, 41, 62], ⟨367, true, (27071/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 55, 57, 22, 36, 41, 14], ⟨137, true, (373227/1000000)⟩⟩, ⟨.polynomial 49, [7, 4], ⟨249, true, (145603/200000)⟩⟩, ⟨.polynomial 50, [2, 11], ⟨135, true, (720967/1000000)⟩⟩, ⟨.polynomial 52, [75, 73, 11], ⟨48, true, (363701/1000000)⟩⟩, ⟨.polynomial 53, [75, 6, 62], ⟨15, true, (40519/100000)⟩⟩, ⟨.polynomial 89, [11, 29, 12], ⟨278, true, (202847/500000)⟩⟩]
def state79 : List Endpoint := [⟨278, true, (202847/500000)⟩, ⟨15, true, (40519/100000)⟩, ⟨48, true, (363701/1000000)⟩, ⟨135, true, (720967/1000000)⟩, ⟨249, true, (145603/200000)⟩, ⟨137, true, (373227/1000000)⟩, ⟨367, true, (27071/250000)⟩, ⟨347, false, (7058/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨278, true, (202847/500000)⟩, ⟨15, true, (40519/100000)⟩, ⟨48, true, (363701/1000000)⟩, ⟨135, true, (720967/1000000)⟩, ⟨249, true, (145603/200000)⟩, ⟨137, true, (373227/1000000)⟩, ⟨347, false, (7058/15625)⟩, ⟨279, false, (79897/200000)⟩, ⟨247, true, (19137/50000)⟩, ⟨345, false, (17447/62500)⟩, ⟨13, true, (202499/500000)⟩, ⟨248, true, (180037/1000000)⟩, ⟨489, true, (368853/1000000)⟩, ⟨139, true, (359073/1000000)⟩, ⟨123, true, (140133/500000)⟩, ⟨379, true, (137261/1000000)⟩, ⟨138, true, (30149/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (202062990781/250000000000)⟩, ⟨489, false, (24744326797/40000000000)⟩, ⟨135, false, (860967/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (139033/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 7, 10, 11, 16, 17, 18, 19, 20, 24, 26, 47, 49, 51, 52, 53, 61, 64, 65, 66, 68, 70, 71, 72, 74, 75, 76, 77, 79] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 7, [28, 16, 27, 3, 17], ⟨358, true, (151133/1000000)⟩⟩, ⟨.polynomial 102, [10, 19, 0, 26, 4], ⟨458, false, (254463/1000000)⟩⟩, ⟨.polynomial 15, [12, 24, 3, 7, 22], ⟨17, true, (43879/200000)⟩⟩, ⟨.polynomial 91, [11, 24, 3, 26, 10], ⟨478, true, (183547/1000000)⟩⟩, ⟨.polynomial 83, [9, 27, 19, 28, 10], ⟨179, true, (105101/1000000)⟩⟩, ⟨.polynomial 67, [16, 18, 17, 19, 9, 21, 22], ⟨289, true, (107493/200000)⟩⟩, ⟨.polynomial 33, [38, 3, 28], ⟨15, true, (81079/200000)⟩⟩, ⟨.polynomial 87, [31, 30, 2], ⟨149, true, (291101/1000000)⟩⟩]
def state80 : List Endpoint := [⟨149, true, (291101/1000000)⟩, ⟨15, true, (81079/200000)⟩, ⟨289, true, (107493/200000)⟩, ⟨179, true, (105101/1000000)⟩, ⟨478, true, (183547/1000000)⟩, ⟨17, true, (43879/200000)⟩, ⟨458, false, (254463/1000000)⟩, ⟨358, true, (151133/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 41, [4, 31, 29], ⟨489, true, (369547/1000000)⟩⟩, ⟨.polynomial 45, [2], ⟨13, true, (81079/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [29, 31, 33, 6, 14, 4], ⟨279, true, (190249/1000000)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (190249/1000000)⟩, ⟨13, true, (81079/200000)⟩, ⟨489, true, (369547/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-81079/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-363701/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-145603/200000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-720967/1000000),[])]
def factor5 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-369547/1000000),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-291101/1000000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-190249/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[10]), ((-838537/1000000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (81079/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((81079/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (363701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((363701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (145603/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((145603/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (720967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((720967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (369547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((369547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (291101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((291101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨279, true, (190249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((190249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (254463/1000000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((254463/1000000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((25273/200000),(399781/1000000)), ((62477/500000),(582613/2000000)), ((626649/1000000),(430427/500000)), ((245033/500000),(198677/250000)), ((626649/1000000),(430427/500000)), ((298643/500000),(435319/500000)), ((97289/250000),(643491/1000000)), ((43873/200000),(749529/2000000)), ((39399/125000),(610957/1000000)), ((156193/250000),(34177/40000)), ((838537/1000000),1), ((25273/200000),(41029/100000)), ((62477/500000),(424989/1000000)), ((842819/1000000),1)]

def box0 : Box := [((126323/1000000),(400803/1000000)), ((4991/40000),(582613/2000000)), ((9779/15625),(860967/1000000)), ((61253/125000),(397403/500000)), ((156633/250000),(860967/1000000)), ((597183/1000000),(871663/1000000)), ((77741/200000),(643727/1000000)), ((219323/1000000),(749529/2000000)), ((312747/1000000),(611431/1000000)), ((624367/1000000),(427399/500000)), ((418969/500000),1), ((126323/1000000),(82149/200000)), ((4991/40000),(425189/1000000)), ((2632/3125),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(400803/1000000)⟩, ⟨0,5,true,(597183/1000000)⟩, ⟨1,3,true,(61253/125000)⟩, ⟨2,12,false,(425189/1000000)⟩, ⟨3,3,false,(39751/50000)⟩, ⟨4,4,true,(156633/250000)⟩, ⟨5,11,false,(82149/200000)⟩, ⟨6,3,false,(397403/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126323/1000000),(400803/1000000)), ((4991/40000),(582613/2000000)), ((9779/15625),(860967/1000000)), ((61253/125000),(397403/500000)), ((156633/250000),(860967/1000000)), ((597183/1000000),(435401/500000)), ((97207/250000),(643521/1000000)), ((219323/1000000),(749529/2000000)), ((19689/62500),(305587/500000)), ((312331/500000),(854537/1000000)), ((418969/500000),1), ((126323/1000000),(82149/200000)), ((4991/40000),(425189/1000000)), ((842721/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(435401/500000)⟩, ⟨7,13,true,(842721/1000000)⟩, ⟨8,6,true,(97207/250000)⟩, ⟨9,9,false,(854537/1000000)⟩, ⟨10,8,true,(19689/62500)⟩, ⟨11,9,true,(312331/500000)⟩, ⟨12,8,false,(305587/500000)⟩, ⟨13,6,false,(643521/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((25273/200000),(79979/200000)), ((124919/1000000),(582613/2000000)), ((156633/250000),(10761/12500)), ((61253/125000),(397403/500000)), ((156633/250000),(10761/12500)), ((597183/1000000),(435401/500000)), ((97207/250000),(643521/1000000)), ((219323/1000000),(749529/2000000)), ((19689/62500),(305587/500000)), ((312331/500000),(854537/1000000)), ((838537/1000000),1), ((126323/1000000),(82149/200000)), ((124919/1000000),(425189/1000000)), ((842721/1000000),1)]
def cutGroup2 : List Cut := [⟨14,2,true,(156633/250000)⟩, ⟨15,10,true,(838537/1000000)⟩, ⟨16,2,false,(10761/12500)⟩, ⟨17,4,false,(10761/12500)⟩, ⟨18,12,true,(124919/1000000)⟩, ⟨19,1,true,(124919/1000000)⟩, ⟨20,0,true,(25273/200000)⟩, ⟨0,0,false,(79979/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25273/200000),(79979/200000)), ((124919/1000000),(582613/2000000)), ((156633/250000),(10761/12500)), ((61253/125000),(198681/250000)), ((313313/500000),(10761/12500)), ((74659/125000),(435351/500000)), ((97207/250000),(643521/1000000)), ((219323/1000000),(749529/2000000)), ((19689/62500),(305587/500000)), ((312331/500000),(854537/1000000)), ((838537/1000000),1), ((25273/200000),(102581/250000)), ((124919/1000000),(425039/1000000)), ((842721/1000000),1)]
def cutGroup3 : List Cut := [⟨0,5,true,(74659/125000)⟩, ⟨21,11,true,(25273/200000)⟩, ⟨2,12,false,(425039/1000000)⟩, ⟨3,3,false,(794753/1000000)⟩, ⟨4,4,true,(313313/500000)⟩, ⟨5,11,false,(102581/250000)⟩, ⟨6,3,false,(198681/250000)⟩, ⟨7,5,false,(435351/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25273/200000),(79979/200000)), ((124919/1000000),(582613/2000000)), ((313313/500000),(10761/12500)), ((61253/125000),(198681/250000)), ((313313/500000),(10761/12500)), ((74659/125000),(435351/500000)), ((77823/200000),(643521/1000000)), ((43873/200000),(749529/2000000)), ((9849/31250),(30551/50000)), ((156181/250000),(854467/1000000)), ((838537/1000000),1), ((25273/200000),(102581/250000)), ((124919/1000000),(425039/1000000)), ((210697/250000),1)]
def cutGroup4 : List Cut := [⟨7,13,true,(210697/250000)⟩, ⟨8,6,true,(77823/200000)⟩, ⟨9,9,false,(854467/1000000)⟩, ⟨10,8,true,(9849/31250)⟩, ⟨11,9,true,(156181/250000)⟩, ⟨12,8,false,(30551/50000)⟩, ⟨22,7,true,(43873/200000)⟩, ⟨14,2,true,(313313/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25273/200000),(399781/1000000)), ((124943/1000000),(582613/2000000)), ((313313/500000),(430427/500000)), ((245033/500000),(198681/250000)), ((313313/500000),(430427/500000)), ((298643/500000),(435351/500000)), ((77823/200000),(643521/1000000)), ((43873/200000),(749529/2000000)), ((9849/31250),(30551/50000)), ((156181/250000),(854467/1000000)), ((838537/1000000),1), ((25273/200000),(102581/250000)), ((124943/1000000),(424989/1000000)), ((210697/250000),1)]
def cutGroup5 : List Cut := [⟨16,2,false,(430427/500000)⟩, ⟨17,4,false,(430427/500000)⟩, ⟨18,12,true,(124943/1000000)⟩, ⟨19,1,true,(124943/1000000)⟩, ⟨0,0,false,(399781/1000000)⟩, ⟨0,5,true,(298643/500000)⟩, ⟨1,3,true,(245033/500000)⟩, ⟨2,12,false,(424989/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25273/200000),(399781/1000000)), ((124943/1000000),(582613/2000000)), ((313313/500000),(430427/500000)), ((245033/500000),(198677/250000)), ((626649/1000000),(430427/500000)), ((298643/500000),(435319/500000)), ((97289/250000),(643521/1000000)), ((43873/200000),(749529/2000000)), ((39399/125000),(30551/50000)), ((156181/250000),(34177/40000)), ((838537/1000000),1), ((25273/200000),(41029/100000)), ((124943/1000000),(424989/1000000)), ((842819/1000000),1)]
def cutGroup6 : List Cut := [⟨4,4,true,(626649/1000000)⟩, ⟨5,11,false,(41029/100000)⟩, ⟨6,3,false,(198677/250000)⟩, ⟨7,5,false,(435319/500000)⟩, ⟨7,13,true,(842819/1000000)⟩, ⟨8,6,true,(97289/250000)⟩, ⟨9,9,false,(34177/40000)⟩, ⟨10,8,true,(39399/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨11,9,true,(156193/250000)⟩, ⟨12,8,false,(610957/1000000)⟩, ⟨13,6,false,(643491/1000000)⟩, ⟨14,2,true,(626649/1000000)⟩, ⟨18,12,true,(62477/500000)⟩, ⟨19,1,true,(62477/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-66334893/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-266998158111/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((16292415139/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-346490635437/2000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-91121365527/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20899230543/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40118441847/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-244693173659/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-47923563639/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11243082187/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-210744890301/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-384118500187/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-22151940687/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1002483123/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((75024347049/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨359, false, (7359/10000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨134, false, (82305654143/100000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨245, false, (62918233813/100000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨235, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨58, false, (174727/200000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨48, false, (668343/1000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨25, false, (207600307639/400000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (198475718623/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (131621903879/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (104700273957/500000000000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨289, true, (812735339709/2000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (201371690257/2000000000000)⟩, ⟨128, true, (727328124591/2000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (42460939977/100000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (32867991521/200000000000)⟩, ⟨69, true, (346490635437/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (97631460009/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (130122256171/500000000000)⟩, ⟨38, true, (99859903133/1000000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨34, true, (354277867949/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (121303225827/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((121303225827/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (332389551963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((332389551963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (404054113267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((404054113267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (308988965487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((308988965487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (22414066029/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((22414066029/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (198565769013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((198565769013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (12375369147/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((12375369147/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (60051793761/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((60051793761/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (7359/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((7359/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430427/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430427/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (38602601503/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((38602601503/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (82305654143/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((82305654143/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437523/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437523/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (101639459501/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((101639459501/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437523/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437523/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43057512139/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43057512139/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (62918233813/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((62918233813/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (7359/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((7359/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (7359/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((7359/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (174727/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((174727/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (744273/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((744273/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (1285815993/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((1285815993/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174727/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174727/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (320355194571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((320355194571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (414094552623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((414094552623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (668343/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((668343/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (744273/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((744273/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (32231036771/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((32231036771/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (430427/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((430427/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (369877743829/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((369877743829/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (433623125349/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((433623125349/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (207600307639/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((207600307639/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1029651604251/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1029651604251/2000000000000))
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
    floor_seed hs (5,1,8) true (198475718623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-198475718623/500000000000))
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
    floor_seed hs (4,5,6) true (131621903879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-131621903879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,7) true (104700273957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-104700273957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (12624630853/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-12624630853/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69573/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69573/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (812735339709/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-812735339709/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (201371690257/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-201371690257/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (727328124591/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-727328124591/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (42460939977/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-42460939977/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (56605211707/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-56605211707/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (32867991521/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-32867991521/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (346490635437/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-346490635437/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (97631460009/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-97631460009/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (130122256171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-130122256171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (99859903133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-99859903133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (626649/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-626649/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (354277867949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-354277867949/1000000000000))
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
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
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 81, 53], ⟨39, true, (71849/200000)⟩⟩, ⟨.polynomial 1, [77, 73, 51], ⟨245, true, (317621/1000000)⟩⟩, ⟨.polynomial 2, [64, 54, 46], ⟨349, true, (1977/5000)⟩⟩, ⟨.polynomial 3, [6, 47, 36], ⟨478, false, (215989/500000)⟩⟩, ⟨.polynomial 4, [101, 90, 99, 96, 35], ⟨13, true, (162283/1000000)⟩⟩, ⟨.polynomial 5, [101, 74, 100, 79, 20], ⟨29, true, (107569/1000000)⟩⟩, ⟨.polynomial 6, [83, 78, 82, 79, 22], ⟨126, true, (14643/100000)⟩⟩, ⟨.polynomial 7, [83, 78, 81, 79, 23], ⟨269, true, (143819/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (143819/1000000)⟩, ⟨126, true, (14643/100000)⟩, ⟨29, true, (107569/1000000)⟩, ⟨13, true, (162283/1000000)⟩, ⟨478, false, (215989/500000)⟩, ⟨349, true, (1977/5000)⟩, ⟨245, true, (317621/1000000)⟩, ⟨39, true, (71849/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 64, 69, 68, 19], ⟨358, true, (25117/200000)⟩⟩, ⟨.polynomial 9, [72, 62, 6, 67, 16], ⟨346, true, (139439/1000000)⟩⟩, ⟨.polynomial 10, [71, 65, 7, 66, 21], ⟨389, true, (82779/500000)⟩⟩, ⟨.polynomial 11, [71, 64, 70, 69, 18], ⟨356, true, (37671/250000)⟩⟩, ⟨.polynomial 12, [92, 55, 86, 73, 22], ⟨248, true, (71493/500000)⟩⟩, ⟨.polynomial 13, [90, 56, 0, 58, 27], ⟨148, true, (226069/1000000)⟩⟩, ⟨.polynomial 14, [106, 56, 99, 74, 37], ⟨357, true, (95847/500000)⟩⟩, ⟨.polynomial 15, [100, 56, 99, 57, 38], ⟨578, true, (64237/500000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (64237/500000)⟩, ⟨357, true, (95847/500000)⟩, ⟨148, true, (226069/1000000)⟩, ⟨248, true, (71493/500000)⟩, ⟨356, true, (37671/250000)⟩, ⟨389, true, (82779/500000)⟩, ⟨346, true, (139439/1000000)⟩, ⟨358, true, (25117/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 58, 102, 73, 25], ⟨17, true, (53977/500000)⟩⟩, ⟨.polynomial 17, [11, 62, 100, 91, 41], ⟨129, true, (114169/1000000)⟩⟩, ⟨.polynomial 18, [92, 51, 83, 62, 21], ⟨279, true, (33119/200000)⟩⟩, ⟨.polynomial 19, [52, 107, 62, 104, 63, 103, 40], ⟨478, true, (148619/1000000)⟩⟩, ⟨.polynomial 20, [84, 3, 71, 110, 83, 105, 29], ⟨47, true, (162427/1000000)⟩⟩, ⟨.polynomial 21, [79, 92, 74, 94, 76, 93, 39], ⟨169, true, (62089/500000)⟩⟩, ⟨.polynomial 22, [68, 11, 57, 83, 66, 78, 26], ⟨378, true, (111521/1000000)⟩⟩, ⟨.polynomial 23, [109, 75, 65, 22, 108, 78, 31], ⟨17, true, (115917/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (115917/1000000)⟩, ⟨378, true, (111521/1000000)⟩, ⟨169, true, (62089/500000)⟩, ⟨47, true, (162427/1000000)⟩, ⟨478, true, (148619/1000000)⟩, ⟨279, true, (33119/200000)⟩, ⟨129, true, (114169/1000000)⟩, ⟨17, true, (53977/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 76, 92, 21, 99, 77, 41], ⟨467, true, (4849/50000)⟩⟩, ⟨.polynomial 25, [117, 70, 111, 22, 20, 72, 34], ⟨49, true, (174387/500000)⟩⟩, ⟨.polynomial 26, [3, 66, 59, 86, 15, 68, 28], ⟨379, true, (22351/200000)⟩⟩, ⟨.polynomial 27, [123, 65, 1, 99, 21, 77, 41], ⟨56, true, (35551/250000)⟩⟩, ⟨.polynomial 28, [124, 65, 102, 113, 22, 77, 52], ⟨257, true, (6067/50000)⟩⟩, ⟨.polynomial 29, [106, 63, 74, 97, 11, 4, 43], ⟨167, true, (20493/200000)⟩⟩, ⟨.polynomial 30, [94, 0, 81, 84, 93, 69, 39], ⟨467, true, (101257/1000000)⟩⟩, ⟨.polynomial 31, [123, 66, 117, 4, 26, 68, 40], ⟨79, true, (121449/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (121449/1000000)⟩, ⟨467, true, (101257/1000000)⟩, ⟨167, true, (20493/200000)⟩, ⟨257, true, (6067/50000)⟩, ⟨56, true, (35551/250000)⟩, ⟨379, true, (22351/200000)⟩, ⟨49, true, (174387/500000)⟩, ⟨467, true, (4849/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (121449/1000000)⟩, ⟨467, true, (101257/1000000)⟩, ⟨257, true, (6067/50000)⟩, ⟨56, true, (35551/250000)⟩, ⟨17, true, (115917/1000000)⟩, ⟨169, true, (62089/500000)⟩, ⟨47, true, (162427/1000000)⟩, ⟨478, true, (148619/1000000)⟩, ⟨279, true, (33119/200000)⟩, ⟨129, true, (114169/1000000)⟩, ⟨578, true, (64237/500000)⟩, ⟨357, true, (95847/500000)⟩, ⟨148, true, (226069/1000000)⟩, ⟨356, true, (37671/250000)⟩, ⟨346, true, (139439/1000000)⟩, ⟨358, true, (25117/200000)⟩, ⟨269, true, (143819/1000000)⟩, ⟨126, true, (14643/100000)⟩, ⟨29, true, (107569/1000000)⟩, ⟨478, false, (215989/500000)⟩, ⟨245, true, (317621/1000000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨359, false, (7359/10000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨245, false, (62918233813/100000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨235, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨58, false, (174727/200000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨48, false, (668343/1000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨289, true, (812735339709/2000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (727328124591/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (32867991521/200000000000)⟩, ⟨69, true, (346490635437/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (97631460009/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (130122256171/500000000000)⟩, ⟨38, true, (99859903133/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨34, true, (354277867949/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 74, 76, 77, 78, 79, 80, 81, 83, 85, 88, 90, 92, 93, 95, 96, 97, 98, 99, 102, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 52, 66, 56, 15, 54, 23], ⟨379, true, (126429/1000000)⟩⟩, ⟨.polynomial 33, [7, 1, 59], ⟨49, true, (94219/250000)⟩⟩, ⟨.polynomial 34, [89, 6, 59], ⟨15, true, (301917/1000000)⟩⟩, ⟨.polynomial 35, [90, 3, 59], ⟨59, true, (307449/1000000)⟩⟩, ⟨.polynomial 36, [85, 80, 17], ⟨235, true, (84171/250000)⟩⟩, ⟨.polynomial 37, [7, 13, 61], ⟨259, true, (75987/200000)⟩⟩, ⟨.polynomial 38, [36, 19, 73], ⟨156, false, (61717/100000)⟩⟩, ⟨.polynomial 39, [18, 6, 63], ⟨359, true, (411123/1000000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (411123/1000000)⟩, ⟨156, false, (61717/100000)⟩, ⟨259, true, (75987/200000)⟩, ⟨235, true, (84171/250000)⟩, ⟨59, true, (307449/1000000)⟩, ⟨15, true, (301917/1000000)⟩, ⟨49, true, (94219/250000)⟩, ⟨379, true, (126429/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 73, 13], ⟨139, true, (155089/500000)⟩⟩, ⟨.polynomial 41, [10, 67, 62], ⟨469, true, (287257/1000000)⟩⟩, ⟨.polynomial 42, [17, 68, 62], ⟨489, true, (334619/1000000)⟩⟩, ⟨.polynomial 43, [21, 67, 63], ⟨589, true, (157237/500000)⟩⟩, ⟨.polynomial 44, [9, 5], ⟨16, true, (29943/250000)⟩⟩, ⟨.polynomial 45, [3, 38], ⟨146, true, (8069/50000)⟩⟩, ⟨.polynomial 46, [11], ⟨13, true, (301917/1000000)⟩⟩, ⟨.polynomial 47, [79], ⟨134, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (301917/1000000)⟩, ⟨146, true, (8069/50000)⟩, ⟨16, true, (29943/250000)⟩, ⟨589, true, (157237/500000)⟩, ⟨489, true, (334619/1000000)⟩, ⟨469, true, (287257/1000000)⟩, ⟨139, true, (155089/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 31, 105, 108, 14, 85, 81], ⟨156, true, (83873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 32, 106, 109, 105, 29, 81], ⟨567, true, (105407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [68, 33, 107, 110, 104, 10, 78], ⟨169, true, (71843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [67, 85, 103, 111, 106, 35, 8], ⟨568, true, (11827/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 78, 25, 108, 115, 97, 38], ⟨267, true, (20151/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 79, 26, 109, 115, 93, 92], ⟨347, true, (111737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [66, 80, 27, 110, 113, 38, 89], ⟨378, true, (32629/250000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (32629/250000)⟩, ⟨347, true, (111737/500000)⟩, ⟨267, true, (20151/200000)⟩, ⟨568, true, (11827/62500)⟩, ⟨169, true, (71843/500000)⟩, ⟨567, true, (105407/1000000)⟩, ⟨156, true, (83873/250000)⟩, ⟨345, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 3, 108, 27, 121, 19, 104], ⟨236, true, (5947/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 80, 109, 12, 114, 89, 87], ⟨456, true, (137139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [64, 39, 102, 1, 121, 11, 23], ⟨16, true, (9573/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [64, 92, 43, 2, 100, 3, 79], ⟨678, true, (123837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [64, 2, 104, 106, 46, 26, 24], ⟨69, true, (176919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 15, 46, 107, 109, 98, 95], ⟨368, true, (113087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 85, 104, 47, 50, 94, 92], ⟨456, true, (34991/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 86, 105, 48, 108, 90, 20], ⟨469, true, (336481/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (336481/1000000)⟩, ⟨456, true, (34991/250000)⟩, ⟨368, true, (113087/1000000)⟩, ⟨69, true, (176919/1000000)⟩, ⟨678, true, (123837/1000000)⟩, ⟨16, true, (9573/62500)⟩, ⟨456, true, (137139/1000000)⟩, ⟨236, true, (5947/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [65, 87, 106, 49, 40, 86, 84], ⟨679, true, (101303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 19, 100, 47, 130, 129, 128], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 90, 33, 45, 19, 31, 119], ⟨17, true, (77647/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [64, 91, 34, 46, 104, 97, 24], ⟨478, true, (155939/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 16, 101, 103, 104, 28], ⟨356, true, (85573/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 17, 102, 104, 106, 49, 26], ⟨468, true, (75513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [65, 95, 98, 101, 131, 130, 23], ⟨37, true, (186381/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [64, 93, 97, 99, 127, 12, 10], ⟨67, true, (30723/250000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (30723/250000)⟩, ⟨37, true, (186381/500000)⟩, ⟨468, true, (75513/500000)⟩, ⟨356, true, (85573/500000)⟩, ⟨478, true, (155939/1000000)⟩, ⟨17, true, (77647/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (101303/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (30723/250000)⟩, ⟨37, true, (186381/500000)⟩, ⟨468, true, (75513/500000)⟩, ⟨356, true, (85573/500000)⟩, ⟨478, true, (155939/1000000)⟩, ⟨17, true, (77647/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (101303/1000000)⟩, ⟨469, true, (336481/1000000)⟩, ⟨456, true, (34991/250000)⟩, ⟨368, true, (113087/1000000)⟩, ⟨678, true, (123837/1000000)⟩, ⟨236, true, (5947/50000)⟩, ⟨347, true, (111737/500000)⟩, ⟨267, true, (20151/200000)⟩, ⟨169, true, (71843/500000)⟩, ⟨567, true, (105407/1000000)⟩, ⟨156, true, (83873/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301917/1000000)⟩, ⟨139, true, (155089/500000)⟩, ⟨359, true, (411123/1000000)⟩, ⟨259, true, (75987/200000)⟩, ⟨379, true, (126429/1000000)⟩, ⟨257, true, (6067/50000)⟩, ⟨129, true, (114169/1000000)⟩, ⟨578, true, (64237/500000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨235, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨58, false, (174727/200000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨48, false, (668343/1000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨289, true, (812735339709/2000000000000)⟩, ⟨128, true, (727328124591/2000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (32867991521/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (97631460009/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (130122256171/500000000000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 20, 21, 22, 23, 24, 25, 31, 32, 34, 39, 42, 49, 50, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 132, 135, 137] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [33, 59, 63, 65, 19, 36], ⟨137, false, (546427/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [33, 59, 64, 5, 52, 46], ⟨78, false, (711267/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [34, 60, 65, 6, 84, 80, 28], ⟨127, true, (219719/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 61, 64, 30, 76, 74, 24], ⟨137, true, (171541/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [34, 62, 65, 31, 7, 14, 74], ⟨367, true, (53371/500000)⟩⟩, ⟨.polynomial 49, [85, 62], ⟨49, true, (208569/500000)⟩⟩, ⟨.polynomial 50, [20, 13], ⟨249, true, (177227/250000)⟩⟩, ⟨.polynomial 51, [2, 23], ⟨135, true, (718999/1000000)⟩⟩]
def state9 : List Endpoint := [⟨135, true, (718999/1000000)⟩, ⟨249, true, (177227/250000)⟩, ⟨49, true, (208569/500000)⟩, ⟨367, true, (53371/500000)⟩, ⟨137, true, (171541/500000)⟩, ⟨127, true, (219719/1000000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [14, 97, 89], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 53, [98, 94, 11], ⟨48, true, (168513/500000)⟩⟩, ⟨.polynomial 54, [98, 15, 72], ⟨15, true, (170647/500000)⟩⟩, ⟨.polynomial 55, [11, 96, 22], ⟨78, true, (339729/1000000)⟩⟩, ⟨.polynomial 56, [24, 91, 15], ⟨235, true, (191543/500000)⟩⟩, ⟨.polynomial 1, [94, 92, 22], ⟨245, true, (81491/250000)⟩⟩, ⟨.polynomial 57, [39, 11, 76], ⟨125, true, (434059/1000000)⟩⟩, ⟨.polynomial 2, [28, 39, 78], ⟨349, true, (442903/1000000)⟩⟩]
def state10 : List Endpoint := [⟨349, true, (442903/1000000)⟩, ⟨125, true, (434059/1000000)⟩, ⟨245, true, (81491/250000)⟩, ⟨235, true, (191543/500000)⟩, ⟨78, true, (339729/1000000)⟩, ⟨15, true, (170647/500000)⟩, ⟨48, true, (168513/500000)⟩, ⟨24, true, (302991/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [88, 26, 76], ⟨138, true, (299087/1000000)⟩⟩, ⟨.polynomial 59, [89, 87, 32], ⟨139, true, (164843/500000)⟩⟩, ⟨.polynomial 3, [22, 81, 76], ⟨489, true, (341939/1000000)⟩⟩, ⟨.polynomial 60, [112, 11, 39, 6, 73], ⟨123, true, (21203/100000)⟩⟩, ⟨.polynomial 61, [111, 92, 40, 23, 57], ⟨36, true, (63861/500000)⟩⟩, ⟨.polynomial 8, [97, 4, 95, 13, 40], ⟨358, true, (75231/500000)⟩⟩, ⟨.polynomial 10, [96, 4, 6, 5, 41], ⟨389, true, (226251/1000000)⟩⟩, ⟨.polynomial 11, [15, 93, 45, 95, 59], ⟨356, true, (175017/1000000)⟩⟩]
def state11 : List Endpoint := [⟨356, true, (175017/1000000)⟩, ⟨389, true, (226251/1000000)⟩, ⟨358, true, (75231/500000)⟩, ⟨36, true, (63861/500000)⟩, ⟨123, true, (21203/100000)⟩, ⟨489, true, (341939/1000000)⟩, ⟨139, true, (164843/500000)⟩, ⟨138, true, (299087/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [108, 5, 17, 98, 62], ⟨248, true, (158179/1000000)⟩⟩, ⟨.polynomial 13, [107, 6, 0, 89, 66], ⟨148, true, (67907/250000)⟩⟩, ⟨.polynomial 14, [117, 88, 114, 18, 75], ⟨357, true, (97661/500000)⟩⟩, ⟨.polynomial 62, [47, 44, 16, 99, 64], ⟨16, true, (154533/1000000)⟩⟩, ⟨.polynomial 16, [48, 90, 17, 24, 65], ⟨17, true, (84317/500000)⟩⟩, ⟨.polynomial 18, [22, 87, 106, 92, 61], ⟨279, true, (83919/500000)⟩⟩, ⟨.polynomial 19, [88, 120, 11, 118, 93, 117, 77], ⟨478, true, (157723/1000000)⟩⟩, ⟨.polynomial 20, [107, 2, 100, 32, 106, 119, 68], ⟨47, true, (202623/1000000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (202623/1000000)⟩, ⟨478, true, (157723/1000000)⟩, ⟨279, true, (83919/500000)⟩, ⟨17, true, (84317/500000)⟩, ⟨16, true, (154533/1000000)⟩, ⟨357, true, (97661/500000)⟩, ⟨148, true, (67907/250000)⟩, ⟨248, true, (158179/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [104, 55, 102, 17, 14, 111, 76], ⟨169, true, (144533/1000000)⟩⟩, ⟨.polynomial 63, [25, 39, 22, 45, 53, 112, 87], ⟨126, true, (44371/250000)⟩⟩, ⟨.polynomial 64, [101, 46, 12, 115, 108, 113, 52], ⟨268, true, (110141/1000000)⟩⟩, ⟨.polynomial 65, [125, 107, 44, 55, 124, 27, 54], ⟨56, true, (184919/1000000)⟩⟩, ⟨.polynomial 66, [125, 18, 44, 56, 30, 108, 55], ⟨69, true, (237231/1000000)⟩⟩, ⟨.polynomial 67, [12, 19, 18, 17, 30, 20, 56], ⟨289, true, (116739/250000)⟩⟩, ⟨.polynomial 68, [13, 108, 19, 50, 31, 48, 77], ⟨346, true, (30981/200000)⟩⟩, ⟨.polynomial 69, [25, 109, 118, 23, 120, 61, 82], ⟨456, true, (74561/500000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (74561/500000)⟩, ⟨346, true, (30981/200000)⟩, ⟨289, true, (116739/250000)⟩, ⟨69, true, (237231/1000000)⟩, ⟨56, true, (184919/1000000)⟩, ⟨268, true, (110141/1000000)⟩, ⟨126, true, (44371/250000)⟩, ⟨169, true, (144533/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨456, true, (74561/500000)⟩, ⟨346, true, (30981/200000)⟩, ⟨289, true, (116739/250000)⟩, ⟨69, true, (237231/1000000)⟩, ⟨56, true, (184919/1000000)⟩, ⟨268, true, (110141/1000000)⟩, ⟨126, true, (44371/250000)⟩, ⟨169, true, (144533/1000000)⟩, ⟨47, true, (202623/1000000)⟩, ⟨478, true, (157723/1000000)⟩, ⟨279, true, (83919/500000)⟩, ⟨17, true, (84317/500000)⟩, ⟨16, true, (154533/1000000)⟩, ⟨357, true, (97661/500000)⟩, ⟨148, true, (67907/250000)⟩, ⟨356, true, (175017/1000000)⟩, ⟨389, true, (226251/1000000)⟩, ⟨358, true, (75231/500000)⟩, ⟨36, true, (63861/500000)⟩, ⟨489, true, (341939/1000000)⟩, ⟨138, true, (299087/1000000)⟩, ⟨78, true, (339729/1000000)⟩, ⟨15, true, (170647/500000)⟩, ⟨48, true, (168513/500000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718999/1000000)⟩, ⟨249, true, (177227/250000)⟩, ⟨137, true, (171541/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨468, true, (75513/500000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (336481/1000000)⟩, ⟨368, true, (113087/1000000)⟩, ⟨236, true, (5947/50000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301917/1000000)⟩, ⟨379, true, (126429/1000000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨58, false, (174727/200000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (97631460009/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 28, 29, 30, 31, 32, 33, 36, 38, 39, 42, 46, 48, 50, 52, 59, 60, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 119, 121, 122, 123, 125, 126, 127, 128, 129, 131, 132, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [25, 91, 22, 1, 36, 0, 62], ⟨146, true, (47847/250000)⟩⟩, ⟨.polynomial 71, [91, 20, 22, 75, 90, 72, 60], ⟨578, true, (131363/1000000)⟩⟩, ⟨.polynomial 72, [84, 70, 79, 35, 27, 32, 37], ⟨568, true, (42463/200000)⟩⟩, ⟨.polynomial 73, [17, 81, 23, 35, 83, 10, 38], ⟨689, true, (193259/1000000)⟩⟩, ⟨.polynomial 31, [96, 71, 26, 41, 40, 73, 51], ⟨79, true, (150439/1000000)⟩⟩, ⟨.polynomial 32, [30, 71, 25, 74, 22, 72, 46], ⟨379, true, (1681/12500)⟩⟩, ⟨.polynomial 74, [24, 97, 7], ⟨34, true, (375627/1000000)⟩⟩, ⟨.polynomial 33, [15, 2, 78], ⟨49, true, (223031/500000)⟩⟩]
def state14 : List Endpoint := [⟨49, true, (223031/500000)⟩, ⟨34, true, (375627/1000000)⟩, ⟨379, true, (1681/12500)⟩, ⟨79, true, (150439/1000000)⟩, ⟨689, true, (193259/1000000)⟩, ⟨568, true, (42463/200000)⟩, ⟨578, true, (131363/1000000)⟩, ⟨146, true, (47847/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [98, 19, 78], ⟨15, true, (177317/500000)⟩⟩, ⟨.polynomial 75, [13, 96, 6], ⟨58, true, (245117/500000)⟩⟩, ⟨.polynomial 76, [22, 97, 78], ⟨18, true, (340533/1000000)⟩⟩, ⟨.polynomial 77, [98, 14, 7], ⟨89, true, (52349/100000)⟩⟩, ⟨.polynomial 36, [46, 95, 27], ⟨235, true, (386957/1000000)⟩⟩, ⟨.polynomial 78, [97, 96, 13], ⟨245, true, (167561/500000)⟩⟩, ⟨.polynomial 39, [27, 8, 83], ⟨359, true, (211401/500000)⟩⟩, ⟨.polynomial 40, [94, 93, 22], ⟨139, true, (330533/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (330533/1000000)⟩, ⟨359, true, (211401/500000)⟩, ⟨245, true, (167561/500000)⟩, ⟨235, true, (386957/1000000)⟩, ⟨89, true, (52349/100000)⟩, ⟨18, true, (340533/1000000)⟩, ⟨58, true, (245117/500000)⟩, ⟨15, true, (177317/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [25, 87, 82], ⟨489, true, (343723/1000000)⟩⟩, ⟨.polynomial 43, [15, 86, 83], ⟨589, true, (317363/1000000)⟩⟩, ⟨.polynomial 79, [41, 83], ⟨248, true, (167417/1000000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (177317/500000)⟩⟩, ⟨.polynomial 48, [45], ⟨345, false, (281001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 22, 112, 39, 12, 46, 98], ⟨156, true, (350153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 23, 113, 40, 112, 35, 98], ⟨567, true, (105863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [86, 24, 114, 41, 111, 7, 95], ⟨169, true, (6199/40000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (6199/40000)⟩, ⟨567, true, (105863/1000000)⟩, ⟨156, true, (350153/1000000)⟩, ⟨345, false, (281001/1000000)⟩, ⟨13, true, (177317/500000)⟩, ⟨248, true, (167417/1000000)⟩, ⟨589, true, (317363/1000000)⟩, ⟨489, true, (343723/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 102, 27, 42, 47, 104, 7], ⟨468, true, (80453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [86, 103, 28, 43, 15, 42, 7], ⟨568, true, (54033/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 96, 37, 116, 57, 109, 32], ⟨267, true, (21749/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 97, 38, 117, 20, 109, 108], ⟨347, true, (226573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 2, 115, 32, 122, 15, 114], ⟨236, true, (31073/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 98, 24, 119, 53, 15, 55], ⟨247, true, (369227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [86, 99, 25, 120, 121, 30, 62], ⟨467, true, (141353/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [87, 100, 26, 121, 54, 106, 14], ⟨478, true, (20571/125000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (20571/125000)⟩, ⟨467, true, (141353/1000000)⟩, ⟨247, true, (369227/1000000)⟩, ⟨236, true, (31073/250000)⟩, ⟨347, true, (226573/1000000)⟩, ⟨267, true, (21749/200000)⟩, ⟨568, true, (54033/250000)⟩, ⟨468, true, (80453/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 31, 38, 116, 118, 112, 52], ⟨368, true, (14407/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 101, 38, 39, 59, 105, 16], ⟨469, true, (171149/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [84, 102, 39, 40, 44, 101, 100], ⟨679, true, (101559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [70, 34, 114, 36, 129, 59, 128], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [83, 106, 63, 49, 16, 27], ⟨17, true, (89823/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [84, 107, 64, 50, 16, 72], ⟨347, false, (467753/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [84, 14, 116, 117, 63, 23], ⟨356, true, (88413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [84, 109, 112, 115, 32, 131, 19], ⟨37, true, (204841/500000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (204841/500000)⟩, ⟨356, true, (88413/500000)⟩, ⟨347, false, (467753/1000000)⟩, ⟨17, true, (89823/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (101559/1000000)⟩, ⟨469, true, (171149/500000)⟩, ⟨368, true, (14407/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (204841/500000)⟩, ⟨356, true, (88413/500000)⟩, ⟨347, false, (467753/1000000)⟩, ⟨17, true, (89823/500000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (101559/1000000)⟩, ⟨469, true, (171149/500000)⟩, ⟨368, true, (14407/125000)⟩, ⟨478, true, (20571/125000)⟩, ⟨467, true, (141353/1000000)⟩, ⟨247, true, (369227/1000000)⟩, ⟨236, true, (31073/250000)⟩, ⟨347, true, (226573/1000000)⟩, ⟨267, true, (21749/200000)⟩, ⟨468, true, (80453/500000)⟩, ⟨169, true, (6199/40000)⟩, ⟨567, true, (105863/1000000)⟩, ⟨156, true, (350153/1000000)⟩, ⟨345, false, (281001/1000000)⟩, ⟨13, true, (177317/500000)⟩, ⟨248, true, (167417/1000000)⟩, ⟨139, true, (330533/1000000)⟩, ⟨359, true, (211401/500000)⟩, ⟨245, true, (167561/500000)⟩, ⟨89, true, (52349/100000)⟩, ⟨18, true, (340533/1000000)⟩, ⟨49, true, (223031/500000)⟩, ⟨379, true, (1681/12500)⟩, ⟨578, true, (131363/1000000)⟩, ⟨456, true, (74561/500000)⟩, ⟨289, true, (116739/250000)⟩, ⟨389, true, (226251/1000000)⟩, ⟨138, true, (299087/1000000)⟩, ⟨48, true, (168513/500000)⟩, ⟨135, true, (718999/1000000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 32, 34, 38, 40, 42, 56, 60, 63, 65, 68, 69, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 66, 70, 72, 33, 25, 24], ⟨78, true, (376437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [44, 67, 71, 73, 80, 33, 32], ⟨378, true, (81699/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 67, 70, 30, 36, 34, 23], ⟨137, true, (91011/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 68, 71, 31, 4, 10, 80], ⟨367, true, (337/3125)⟩⟩, ⟨.polynomial 50, [17, 9], ⟨249, true, (358577/500000)⟩⟩, ⟨.polynomial 51, [1, 21], ⟨135, true, (720553/1000000)⟩⟩, ⟨.polynomial 52, [10, 95, 89], ⟨24, true, (153043/500000)⟩⟩, ⟨.polynomial 53, [96, 93, 21], ⟨48, true, (173453/500000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (173453/500000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (720553/1000000)⟩, ⟨249, true, (358577/500000)⟩, ⟨367, true, (337/3125)⟩, ⟨137, true, (91011/250000)⟩, ⟨378, true, (81699/500000)⟩, ⟨78, true, (376437/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [96, 11, 77], ⟨15, true, (182823/500000)⟩⟩, ⟨.polynomial 56, [20, 91, 10], ⟨235, true, (197059/500000)⟩⟩, ⟨.polynomial 80, [21, 23, 6], ⟨237, true, (340877/1000000)⟩⟩, ⟨.polynomial 2, [23, 38, 81], ⟨349, true, (454053/1000000)⟩⟩, ⟨.polynomial 58, [90, 19, 79], ⟨138, true, (37657/125000)⟩⟩, ⟨.polynomial 59, [91, 90, 28], ⟨139, true, (13639/40000)⟩⟩, ⟨.polynomial 3, [22, 84, 79], ⟨489, true, (43821/125000)⟩⟩, ⟨.polynomial 60, [107, 9, 34, 5, 76], ⟨123, true, (120101/500000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (120101/500000)⟩, ⟨489, true, (43821/125000)⟩, ⟨139, true, (13639/40000)⟩, ⟨138, true, (37657/125000)⟩, ⟨349, true, (454053/1000000)⟩, ⟨237, true, (340877/1000000)⟩, ⟨235, true, (197059/500000)⟩, ⟨15, true, (182823/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [106, 94, 35, 17, 63], ⟨36, true, (70271/500000)⟩⟩, ⟨.polynomial 8, [98, 4, 96, 11, 54], ⟨358, true, (151081/1000000)⟩⟩, ⟨.polynomial 10, [97, 4, 6, 5, 55], ⟨389, true, (116849/500000)⟩⟩, ⟨.polynomial 13, [103, 4, 39, 90, 70], ⟨148, true, (56031/200000)⟩⟩, ⟨.polynomial 81, [30, 5, 40, 90, 71], ⟨478, true, (33143/200000)⟩⟩, ⟨.polynomial 82, [111, 97, 12, 102, 68], ⟨45, true, (65549/250000)⟩⟩, ⟨.polynomial 14, [112, 91, 110, 16, 79], ⟨357, true, (48887/250000)⟩⟩, ⟨.polynomial 62, [42, 40, 14, 101, 70], ⟨16, true, (183749/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (183749/1000000)⟩, ⟨357, true, (48887/250000)⟩, ⟨45, true, (65549/250000)⟩, ⟨478, true, (33143/200000)⟩, ⟨148, true, (56031/200000)⟩, ⟨389, true, (116849/500000)⟩, ⟨358, true, (151081/1000000)⟩, ⟨36, true, (70271/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [43, 93, 15, 21, 71], ⟨17, true, (96469/500000)⟩⟩, ⟨.polynomial 83, [22, 95, 52, 97, 27], ⟨179, true, (99117/1000000)⟩⟩, ⟨.polynomial 18, [21, 91, 56, 96, 68], ⟨279, true, (178197/1000000)⟩⟩, ⟨.polynomial 20, [108, 2, 103, 27, 107, 115, 74], ⟨47, true, (218517/1000000)⟩⟩, ⟨.polynomial 63, [22, 32, 19, 39, 47, 110, 89], ⟨126, true, (191619/1000000)⟩⟩, ⟨.polynomial 64, [103, 40, 11, 112, 108, 111, 47], ⟨268, true, (30479/250000)⟩⟩, ⟨.polynomial 65, [8, 108, 59, 49, 119, 24, 67], ⟨56, true, (20011/100000)⟩⟩, ⟨.polynomial 84, [9, 18, 105, 50, 23, 25, 68], ⟨58, true, (501987/1000000)⟩⟩]
def state22 : List Endpoint := [⟨58, true, (501987/1000000)⟩, ⟨56, true, (20011/100000)⟩, ⟨268, true, (30479/250000)⟩, ⟨126, true, (191619/1000000)⟩, ⟨47, true, (218517/1000000)⟩, ⟨279, true, (178197/1000000)⟩, ⟨179, true, (99117/1000000)⟩, ⟨17, true, (96469/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 85, [121, 29, 41, 51, 4, 110, 69], ⟨67, true, (144669/1000000)⟩⟩, ⟨.polynomial 66, [122, 19, 39, 52, 59, 111, 70], ⟨69, true, (134941/500000)⟩⟩, ⟨.polynomial 67, [54, 20, 19, 18, 29, 21, 71], ⟨289, true, (99123/200000)⟩⟩, ⟨.polynomial 68, [55, 112, 20, 46, 30, 42, 84], ⟨346, true, (162047/1000000)⟩⟩, ⟨.polynomial 69, [59, 113, 118, 24, 119, 58, 89], ⟨456, true, (38291/250000)⟩⟩, ⟨.polynomial 70, [31, 126, 28, 1, 56, 0, 98], ⟨146, true, (26221/125000)⟩⟩, ⟨.polynomial 71, [126, 23, 37, 111, 6, 108, 96], ⟨578, true, (138007/1000000)⟩⟩, ⟨.polynomial 86, [118, 13, 24, 36, 20, 111, 87], ⟨178, true, (12837/62500)⟩⟩]
def state23 : List Endpoint := [⟨178, true, (12837/62500)⟩, ⟨578, true, (138007/1000000)⟩, ⟨146, true, (26221/125000)⟩, ⟨456, true, (38291/250000)⟩, ⟨346, true, (162047/1000000)⟩, ⟨289, true, (99123/200000)⟩, ⟨69, true, (134941/500000)⟩, ⟨67, true, (144669/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨178, true, (12837/62500)⟩, ⟨578, true, (138007/1000000)⟩, ⟨146, true, (26221/125000)⟩, ⟨456, true, (38291/250000)⟩, ⟨346, true, (162047/1000000)⟩, ⟨289, true, (99123/200000)⟩, ⟨69, true, (134941/500000)⟩, ⟨67, true, (144669/1000000)⟩, ⟨56, true, (20011/100000)⟩, ⟨268, true, (30479/250000)⟩, ⟨126, true, (191619/1000000)⟩, ⟨47, true, (218517/1000000)⟩, ⟨279, true, (178197/1000000)⟩, ⟨179, true, (99117/1000000)⟩, ⟨17, true, (96469/500000)⟩, ⟨16, true, (183749/1000000)⟩, ⟨357, true, (48887/250000)⟩, ⟨478, true, (33143/200000)⟩, ⟨148, true, (56031/200000)⟩, ⟨389, true, (116849/500000)⟩, ⟨358, true, (151081/1000000)⟩, ⟨36, true, (70271/500000)⟩, ⟨139, true, (13639/40000)⟩, ⟨138, true, (37657/125000)⟩, ⟨237, true, (340877/1000000)⟩, ⟨15, true, (182823/500000)⟩, ⟨48, true, (173453/500000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (720553/1000000)⟩, ⟨249, true, (358577/500000)⟩, ⟨137, true, (91011/250000)⟩, ⟨378, true, (81699/500000)⟩, ⟨78, true, (376437/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (171149/500000)⟩, ⟨368, true, (14407/125000)⟩, ⟨468, true, (80453/500000)⟩, ⟨169, true, (6199/40000)⟩, ⟨13, true, (177317/500000)⟩, ⟨379, true, (1681/12500)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 39, 44, 46, 47, 54, 55, 59, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [83, 71, 78, 35, 28, 36, 42], ⟨568, true, (111677/500000)⟩⟩, ⟨.polynomial 73, [19, 80, 24, 35, 82, 38, 43], ⟨689, true, (49787/250000)⟩⟩, ⟨.polynomial 31, [94, 15, 27, 41, 40, 74, 54], ⟨79, true, (167583/1000000)⟩⟩, ⟨.polynomial 32, [31, 73, 26, 75, 23, 16, 49], ⟨379, true, (34031/250000)⟩⟩, ⟨.polynomial 74, [25, 95, 8], ⟨34, true, (395589/1000000)⟩⟩, ⟨.polynomial 33, [16, 2, 79], ⟨49, true, (4791/10000)⟩⟩, ⟨.polynomial 34, [96, 20, 79], ⟨15, true, (189469/500000)⟩⟩, ⟨.polynomial 75, [15, 95, 6], ⟨58, true, (32279/62500)⟩⟩]
def state24 : List Endpoint := [⟨58, true, (32279/62500)⟩, ⟨15, true, (189469/500000)⟩, ⟨49, true, (4791/10000)⟩, ⟨34, true, (395589/1000000)⟩, ⟨379, true, (34031/250000)⟩, ⟨79, true, (167583/1000000)⟩, ⟨689, true, (49787/250000)⟩, ⟨568, true, (111677/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [23, 96, 79], ⟨18, true, (369749/1000000)⟩⟩, ⟨.polynomial 77, [97, 15, 7], ⟨89, true, (56203/100000)⟩⟩, ⟨.polynomial 78, [95, 94, 13], ⟨245, true, (84791/250000)⟩⟩, ⟨.polynomial 39, [27, 7, 83], ⟨359, true, (13271/31250)⟩⟩, ⟨.polynomial 87, [87, 86, 25], ⟨149, true, (285117/1000000)⟩⟩, ⟨.polynomial 42, [30, 87, 83], ⟨489, true, (70343/200000)⟩⟩, ⟨.polynomial 88, [87, 15, 14], ⟨158, true, (436399/1000000)⟩⟩, ⟨.polynomial 79, [41, 84], ⟨248, true, (6893/40000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (6893/40000)⟩, ⟨158, true, (436399/1000000)⟩, ⟨489, true, (70343/200000)⟩, ⟨149, true, (285117/1000000)⟩, ⟨359, true, (13271/31250)⟩, ⟨245, true, (84791/250000)⟩, ⟨89, true, (56203/100000)⟩, ⟨18, true, (369749/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [9], ⟨13, true, (189469/500000)⟩⟩, ⟨.polynomial 48, [45], ⟨345, false, (279447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [85, 22, 109, 39, 11, 46, 96], ⟨156, true, (178201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 23, 110, 40, 109, 35, 96], ⟨567, true, (26473/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [87, 24, 111, 41, 109, 42, 7], ⟨169, true, (160673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 100, 27, 42, 47, 102, 7], ⟨468, true, (167429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 101, 28, 43, 54, 53, 92], ⟨678, true, (37323/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 96, 37, 113, 56, 107, 33], ⟨267, true, (55623/500000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (55623/500000)⟩, ⟨678, true, (37323/250000)⟩, ⟨468, true, (167429/1000000)⟩, ⟨169, true, (160673/1000000)⟩, ⟨567, true, (26473/250000)⟩, ⟨156, true, (178201/500000)⟩, ⟨345, false, (279447/1000000)⟩, ⟨13, true, (189469/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [86, 97, 38, 114, 19, 107, 106], ⟨347, true, (229471/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [87, 98, 39, 115, 17, 10], ⟨578, true, (138309/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [87, 98, 23, 116, 53, 15, 55], ⟨247, true, (374171/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [88, 99, 24, 117, 118, 30, 61], ⟨467, true, (18093/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [68, 5, 116, 35, 122, 52, 115], ⟨236, true, (12541/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 31, 39, 114, 116, 110, 52], ⟨368, true, (11549/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [86, 104, 42, 3, 86], ⟨279, false, (3263/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [87, 105, 43, 4, 15, 17], ⟨478, true, (42177/250000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (42177/250000)⟩, ⟨279, false, (3263/8000)⟩, ⟨368, true, (11549/100000)⟩, ⟨236, true, (12541/100000)⟩, ⟨467, true, (18093/125000)⟩, ⟨247, true, (374171/1000000)⟩, ⟨578, true, (138309/1000000)⟩, ⟨347, true, (229471/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [87, 103, 41, 42, 61, 19, 18], ⟨469, true, (14009/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [88, 104, 42, 43, 45, 46, 103], ⟨679, true, (103661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [76, 36, 114, 38, 128, 61, 127], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [87, 108, 65, 51, 18, 28], ⟨17, true, (40237/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [88, 109, 66, 52, 18, 78], ⟨347, false, (228191/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [88, 16, 116, 117, 65, 25], ⟨356, true, (44339/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [88, 111, 113, 115, 33, 130, 21], ⟨37, true, (107151/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [87, 52, 113, 114, 65, 30, 29], ⟨78, true, (198137/500000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (198137/500000)⟩, ⟨37, true, (107151/250000)⟩, ⟨356, true, (44339/250000)⟩, ⟨347, false, (228191/500000)⟩, ⟨17, true, (40237/200000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (103661/1000000)⟩, ⟨469, true, (14009/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨78, true, (198137/500000)⟩, ⟨37, true, (107151/250000)⟩, ⟨356, true, (44339/250000)⟩, ⟨347, false, (228191/500000)⟩, ⟨17, true, (40237/200000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (103661/1000000)⟩, ⟨469, true, (14009/40000)⟩, ⟨478, true, (42177/250000)⟩, ⟨279, false, (3263/8000)⟩, ⟨368, true, (11549/100000)⟩, ⟨236, true, (12541/100000)⟩, ⟨467, true, (18093/125000)⟩, ⟨247, true, (374171/1000000)⟩, ⟨578, true, (138309/1000000)⟩, ⟨347, true, (229471/1000000)⟩, ⟨267, true, (55623/500000)⟩, ⟨678, true, (37323/250000)⟩, ⟨468, true, (167429/1000000)⟩, ⟨169, true, (160673/1000000)⟩, ⟨567, true, (26473/250000)⟩, ⟨156, true, (178201/500000)⟩, ⟨345, false, (279447/1000000)⟩, ⟨13, true, (189469/500000)⟩, ⟨248, true, (6893/40000)⟩, ⟨149, true, (285117/1000000)⟩, ⟨359, true, (13271/31250)⟩, ⟨245, true, (84791/250000)⟩, ⟨89, true, (56203/100000)⟩, ⟨49, true, (4791/10000)⟩, ⟨379, true, (34031/250000)⟩, ⟨456, true, (38291/250000)⟩, ⟨289, true, (99123/200000)⟩, ⟨268, true, (30479/250000)⟩, ⟨179, true, (99117/1000000)⟩, ⟨389, true, (116849/500000)⟩, ⟨139, true, (13639/40000)⟩, ⟨138, true, (37657/125000)⟩, ⟨135, true, (720553/1000000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 34, 36, 43, 45, 49, 53, 59, 62, 63, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [47, 34, 73, 74, 80, 37, 35], ⟨378, true, (165393/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 70, 72, 15, 39, 38, 37], ⟨137, true, (368177/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 71, 73, 16, 4, 12, 80], ⟨367, true, (107947/1000000)⟩⟩, ⟨.polynomial 50, [19, 9], ⟨249, true, (721757/1000000)⟩⟩, ⟨.polynomial 51, [1, 24], ⟨135, true, (720689/1000000)⟩⟩, ⟨.polynomial 52, [10, 95, 89], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 53, [96, 93, 24], ⟨48, true, (353429/1000000)⟩⟩, ⟨.polynomial 54, [96, 11, 79], ⟨15, true, (77437/200000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (77437/200000)⟩, ⟨48, true, (353429/1000000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (720689/1000000)⟩, ⟨249, true, (721757/1000000)⟩, ⟨367, true, (107947/1000000)⟩, ⟨137, true, (368177/1000000)⟩, ⟨378, true, (165393/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [19, 91, 10], ⟨235, true, (197883/500000)⟩⟩, ⟨.polynomial 80, [20, 25, 6], ⟨237, true, (344603/1000000)⟩⟩, ⟨.polynomial 89, [26, 43, 27], ⟨278, true, (191227/500000)⟩⟩, ⟨.polynomial 2, [26, 41, 84], ⟨349, true, (91719/200000)⟩⟩, ⟨.polynomial 58, [91, 22, 82], ⟨138, true, (30149/100000)⟩⟩, ⟨.polynomial 59, [92, 91, 32], ⟨139, true, (346673/1000000)⟩⟩, ⟨.polynomial 3, [22, 87, 83], ⟨489, true, (88677/250000)⟩⟩, ⟨.polynomial 60, [107, 10, 38, 6, 80], ⟨123, true, (252069/1000000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (252069/1000000)⟩, ⟨489, true, (88677/250000)⟩, ⟨139, true, (346673/1000000)⟩, ⟨138, true, (30149/100000)⟩, ⟨349, true, (91719/200000)⟩, ⟨278, true, (191227/500000)⟩, ⟨237, true, (344603/1000000)⟩, ⟨235, true, (197883/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 90, [39, 13, 17, 95, 56], ⟨36, true, (73903/500000)⟩⟩, ⟨.polynomial 8, [99, 4, 97, 12, 58], ⟨358, true, (18893/125000)⟩⟩, ⟨.polynomial 10, [98, 4, 6, 5, 59], ⟨389, true, (739/3125)⟩⟩, ⟨.polynomial 13, [104, 4, 43, 44, 74], ⟨148, true, (285603/1000000)⟩⟩, ⟨.polynomial 82, [111, 97, 12, 102, 71], ⟨45, true, (132839/500000)⟩⟩, ⟨.polynomial 14, [112, 93, 110, 16, 82], ⟨357, true, (195567/1000000)⟩⟩, ⟨.polynomial 62, [45, 43, 14, 101, 73], ⟨16, true, (24839/125000)⟩⟩, ⟨.polynomial 16, [46, 95, 15, 21, 74], ⟨17, true, (206531/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (206531/1000000)⟩, ⟨16, true, (24839/125000)⟩, ⟨357, true, (195567/1000000)⟩, ⟨45, true, (132839/500000)⟩, ⟨148, true, (285603/1000000)⟩, ⟨389, true, (739/3125)⟩, ⟨358, true, (18893/125000)⟩, ⟨36, true, (73903/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 91, [37, 93, 13, 97, 33], ⟨478, true, (86259/500000)⟩⟩, ⟨.polynomial 83, [23, 98, 55, 99, 28], ⟨179, true, (25691/250000)⟩⟩, ⟨.polynomial 18, [22, 95, 58, 99, 72], ⟨279, true, (183203/1000000)⟩⟩, ⟨.polynomial 20, [109, 3, 104, 28, 108, 116, 78], ⟨47, true, (113423/500000)⟩⟩, ⟨.polynomial 63, [23, 33, 20, 39, 51, 111, 93], ⟨126, true, (19821/100000)⟩⟩, ⟨.polynomial 64, [104, 40, 11, 113, 109, 112, 51], ⟨268, true, (122987/1000000)⟩⟩, ⟨.polynomial 92, [24, 109, 114, 53, 120, 14, 71], ⟨26, true, (30231/250000)⟩⟩, ⟨.polynomial 65, [10, 110, 62, 54, 121, 26, 72], ⟨56, true, (207727/1000000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (207727/1000000)⟩, ⟨26, true, (30231/250000)⟩, ⟨268, true, (122987/1000000)⟩, ⟨126, true, (19821/100000)⟩, ⟨47, true, (113423/500000)⟩, ⟨279, true, (183203/1000000)⟩, ⟨179, true, (25691/250000)⟩, ⟨478, true, (86259/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 85, [122, 30, 44, 55, 4, 111, 73], ⟨67, true, (19103/125000)⟩⟩, ⟨.polynomial 66, [123, 19, 40, 56, 62, 112, 74], ⟨69, true, (290583/1000000)⟩⟩, ⟨.polynomial 67, [58, 20, 19, 18, 30, 21, 75], ⟨289, true, (508673/1000000)⟩⟩, ⟨.polynomial 68, [59, 113, 20, 46, 31, 45, 88], ⟨346, true, (164409/1000000)⟩⟩, ⟨.polynomial 69, [63, 114, 119, 24, 120, 62, 93], ⟨456, true, (30897/200000)⟩⟩, ⟨.polynomial 93, [60, 44, 23, 127, 125, 1, 101], ⟨146, true, (22369/100000)⟩⟩, ⟨.polynomial 94, [31, 109, 23, 127, 66, 114, 100], ⟨578, true, (142631/1000000)⟩⟩, ⟨.polynomial 73, [19, 117, 26, 46, 119, 58, 80], ⟨689, true, (51003/250000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (51003/250000)⟩, ⟨578, true, (142631/1000000)⟩, ⟨146, true, (22369/100000)⟩, ⟨456, true, (30897/200000)⟩, ⟨346, true, (164409/1000000)⟩, ⟨289, true, (508673/1000000)⟩, ⟨69, true, (290583/1000000)⟩, ⟨67, true, (19103/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨689, true, (51003/250000)⟩, ⟨578, true, (142631/1000000)⟩, ⟨146, true, (22369/100000)⟩, ⟨456, true, (30897/200000)⟩, ⟨346, true, (164409/1000000)⟩, ⟨289, true, (508673/1000000)⟩, ⟨69, true, (290583/1000000)⟩, ⟨67, true, (19103/125000)⟩, ⟨56, true, (207727/1000000)⟩, ⟨26, true, (30231/250000)⟩, ⟨268, true, (122987/1000000)⟩, ⟨126, true, (19821/100000)⟩, ⟨47, true, (113423/500000)⟩, ⟨279, true, (183203/1000000)⟩, ⟨179, true, (25691/250000)⟩, ⟨478, true, (86259/500000)⟩, ⟨17, true, (206531/1000000)⟩, ⟨16, true, (24839/125000)⟩, ⟨357, true, (195567/1000000)⟩, ⟨389, true, (739/3125)⟩, ⟨358, true, (18893/125000)⟩, ⟨36, true, (73903/500000)⟩, ⟨139, true, (346673/1000000)⟩, ⟨138, true, (30149/100000)⟩, ⟨237, true, (344603/1000000)⟩, ⟨15, true, (77437/200000)⟩, ⟨48, true, (353429/1000000)⟩, ⟨135, true, (720689/1000000)⟩, ⟨249, true, (721757/1000000)⟩, ⟨137, true, (368177/1000000)⟩, ⟨378, true, (165393/1000000)⟩, ⟨78, true, (198137/500000)⟩, ⟨469, true, (14009/40000)⟩, ⟨13, true, (189469/500000)⟩, ⟨379, true, (34031/250000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 26, 27, 30, 32, 33, 35, 36, 38, 39, 40, 47, 63, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 31, [87, 14, 25, 34, 33, 67, 47], ⟨79, true, (176967/1000000)⟩⟩, ⟨.polynomial 32, [28, 66, 24, 68, 21, 15, 42], ⟨379, true, (17107/125000)⟩⟩, ⟨.polynomial 95, [11, 88, 82], ⟨24, true, (76731/250000)⟩⟩, ⟨.polynomial 74, [24, 89, 7], ⟨34, true, (81043/200000)⟩⟩, ⟨.polynomial 33, [16, 3, 73], ⟨49, true, (496813/1000000)⟩⟩, ⟨.polynomial 34, [90, 21, 73], ⟨15, true, (392531/1000000)⟩⟩, ⟨.polynomial 35, [91, 5, 73], ⟨59, true, (362967/1000000)⟩⟩, ⟨.polynomial 76, [24, 90, 73], ⟨18, true, (48089/125000)⟩⟩]
def state34 : List Endpoint := [⟨18, true, (48089/125000)⟩, ⟨59, true, (362967/1000000)⟩, ⟨15, true, (392531/1000000)⟩, ⟨49, true, (496813/1000000)⟩, ⟨34, true, (81043/200000)⟩, ⟨24, true, (76731/250000)⟩, ⟨379, true, (17107/125000)⟩, ⟨79, true, (176967/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 77, [91, 14, 8], ⟨89, true, (117519/200000)⟩⟩, ⟨.polynomial 78, [89, 88, 12], ⟨245, true, (68097/200000)⟩⟩, ⟨.polynomial 39, [28, 8, 77], ⟨359, true, (425423/1000000)⟩⟩, ⟨.polynomial 87, [81, 80, 25], ⟨149, true, (72191/250000)⟩⟩, ⟨.polynomial 42, [27, 81, 77], ⟨489, true, (179259/500000)⟩⟩, ⟨.polynomial 79, [39, 77], ⟨248, true, (35113/200000)⟩⟩, ⟨.polynomial 46, [8], ⟨13, true, (392531/1000000)⟩⟩, ⟨.polynomial 48, [42], ⟨345, false, (279311/1000000)⟩⟩]
def state35 : List Endpoint := [⟨345, false, (279311/1000000)⟩, ⟨13, true, (392531/1000000)⟩, ⟨248, true, (35113/200000)⟩, ⟨489, true, (179259/500000)⟩, ⟨149, true, (72191/250000)⟩, ⟨359, true, (425423/1000000)⟩, ⟨245, true, (68097/200000)⟩, ⟨89, true, (117519/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [78, 20, 102, 37, 10, 43, 89], ⟨156, true, (359759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 21, 103, 38, 102, 35, 89], ⟨567, true, (52947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [80, 22, 104, 39, 102, 40, 6], ⟨169, true, (32801/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 93, 25, 40, 45, 95, 6], ⟨468, true, (85881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 94, 26, 41, 51, 50, 85], ⟨678, true, (154109/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [78, 89, 37, 106, 30, 100, 32], ⟨267, true, (28081/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [79, 90, 38, 107, 18, 100, 99], ⟨347, true, (57717/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 90, 22, 108, 20, 13, 51], ⟨247, true, (376169/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (376169/1000000)⟩, ⟨347, true, (57717/250000)⟩, ⟨267, true, (28081/250000)⟩, ⟨678, true, (154109/1000000)⟩, ⟨468, true, (85881/500000)⟩, ⟨169, true, (32801/200000)⟩, ⟨567, true, (52947/500000)⟩, ⟨156, true, (359759/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [80, 91, 23, 109, 110, 27, 56], ⟨467, true, (147133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [60, 4, 108, 32, 113, 49, 107], ⟨236, true, (125897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 28, 37, 106, 108, 102, 49], ⟨368, true, (23103/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 96, 40, 3, 78], ⟨279, false, (405877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [79, 97, 41, 4, 14, 15], ⟨478, true, (8639/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [79, 95, 39, 40, 57, 17, 16], ⟨469, true, (355291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [80, 96, 40, 41, 43, 44, 95], ⟨679, true, (104793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [78, 99, 60, 49, 16, 25], ⟨17, true, (105143/500000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (105143/500000)⟩, ⟨679, true, (104793/1000000)⟩, ⟨469, true, (355291/1000000)⟩, ⟨478, true, (8639/50000)⟩, ⟨279, false, (405877/1000000)⟩, ⟨368, true, (23103/200000)⟩, ⟨236, true, (125897/1000000)⟩, ⟨467, true, (147133/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [79, 100, 61, 50, 16, 69], ⟨347, false, (113551/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [79, 14, 107, 108, 60, 22], ⟨356, true, (88747/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [79, 102, 104, 106, 30, 121, 19], ⟨37, true, (219449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 49, 104, 105, 61, 27, 26], ⟨78, true, (204249/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [79, 50, 105, 106, 112, 59, 55], ⟨378, true, (166019/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 102, 104, 38, 64, 60, 59], ⟨137, true, (92457/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 103, 105, 39, 4, 11, 112], ⟨367, true, (10797/100000)⟩⟩, ⟨.polynomial 50, [17, 8], ⟨249, true, (723967/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (723967/1000000)⟩, ⟨367, true, (10797/100000)⟩, ⟨137, true, (92457/250000)⟩, ⟨378, true, (166019/1000000)⟩, ⟨78, true, (204249/500000)⟩, ⟨37, true, (219449/500000)⟩, ⟨356, true, (88747/500000)⟩, ⟨347, false, (113551/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨249, true, (723967/1000000)⟩, ⟨367, true, (10797/100000)⟩, ⟨137, true, (92457/250000)⟩, ⟨378, true, (166019/1000000)⟩, ⟨78, true, (204249/500000)⟩, ⟨37, true, (219449/500000)⟩, ⟨356, true, (88747/500000)⟩, ⟨347, false, (113551/250000)⟩, ⟨17, true, (105143/500000)⟩, ⟨469, true, (355291/1000000)⟩, ⟨478, true, (8639/50000)⟩, ⟨279, false, (405877/1000000)⟩, ⟨368, true, (23103/200000)⟩, ⟨236, true, (125897/1000000)⟩, ⟨467, true, (147133/1000000)⟩, ⟨247, true, (376169/1000000)⟩, ⟨347, true, (57717/250000)⟩, ⟨267, true, (28081/250000)⟩, ⟨678, true, (154109/1000000)⟩, ⟨468, true, (85881/500000)⟩, ⟨169, true, (32801/200000)⟩, ⟨567, true, (52947/500000)⟩, ⟨156, true, (359759/1000000)⟩, ⟨345, false, (279311/1000000)⟩, ⟨13, true, (392531/1000000)⟩, ⟨248, true, (35113/200000)⟩, ⟨149, true, (72191/250000)⟩, ⟨359, true, (425423/1000000)⟩, ⟨245, true, (68097/200000)⟩, ⟨89, true, (117519/200000)⟩, ⟨59, true, (362967/1000000)⟩, ⟨49, true, (496813/1000000)⟩, ⟨24, true, (76731/250000)⟩, ⟨379, true, (17107/125000)⟩, ⟨456, true, (30897/200000)⟩, ⟨289, true, (508673/1000000)⟩, ⟨56, true, (207727/1000000)⟩, ⟨26, true, (30231/250000)⟩, ⟨268, true, (122987/1000000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 35, 37, 38, 43, 45, 48, 49, 50, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [1, 21], ⟨135, true, (360357/500000)⟩⟩, ⟨.polynomial 53, [91, 88, 20], ⟨48, true, (178881/500000)⟩⟩, ⟨.polynomial 54, [91, 10, 74], ⟨15, true, (198143/500000)⟩⟩, ⟨.polynomial 56, [16, 86, 9], ⟨235, true, (396391/1000000)⟩⟩, ⟨.polynomial 80, [17, 21, 5], ⟨237, true, (346191/1000000)⟩⟩, ⟨.polynomial 89, [22, 43, 23], ⟨278, true, (19471/50000)⟩⟩, ⟨.polynomial 2, [22, 39, 79], ⟨349, true, (115181/250000)⟩⟩, ⟨.polynomial 58, [86, 19, 77], ⟨138, true, (60303/200000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (60303/200000)⟩, ⟨349, true, (115181/250000)⟩, ⟨278, true, (19471/50000)⟩, ⟨237, true, (346191/1000000)⟩, ⟨235, true, (396391/1000000)⟩, ⟨15, true, (198143/500000)⟩, ⟨48, true, (178881/500000)⟩, ⟨135, true, (360357/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 59, [87, 86, 28], ⟨139, true, (70001/200000)⟩⟩, ⟨.polynomial 3, [19, 82, 78], ⟨489, true, (17939/50000)⟩⟩, ⟨.polynomial 60, [102, 9, 34, 6, 75], ⟨123, true, (129303/500000)⟩⟩, ⟨.polynomial 90, [35, 12, 16, 90, 51], ⟨36, true, (7613/50000)⟩⟩, ⟨.polynomial 8, [94, 4, 92, 11, 53], ⟨358, true, (9447/62500)⟩⟩, ⟨.polynomial 10, [93, 4, 6, 5, 54], ⟨389, true, (29727/125000)⟩⟩, ⟨.polynomial 11, [13, 92, 41, 93, 64], ⟨356, true, (88749/500000)⟩⟩, ⟨.polynomial 13, [100, 5, 40, 41, 70], ⟨148, true, (36253/125000)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (36253/125000)⟩, ⟨356, true, (88749/500000)⟩, ⟨389, true, (29727/125000)⟩, ⟨358, true, (9447/62500)⟩, ⟨36, true, (7613/50000)⟩, ⟨123, true, (129303/500000)⟩, ⟨489, true, (17939/50000)⟩, ⟨139, true, (70001/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 82, [107, 93, 13, 98, 67], ⟨45, true, (267149/1000000)⟩⟩, ⟨.polynomial 14, [108, 89, 106, 16, 78], ⟨357, true, (195571/1000000)⟩⟩, ⟨.polynomial 62, [42, 40, 15, 97, 69], ⟨16, true, (103427/500000)⟩⟩, ⟨.polynomial 16, [43, 91, 16, 21, 70], ⟨17, true, (53163/250000)⟩⟩, ⟨.polynomial 91, [35, 89, 14, 93, 31], ⟨478, true, (87711/500000)⟩⟩, ⟨.polynomial 83, [23, 94, 54, 95, 28], ⟨179, true, (20749/200000)⟩⟩, ⟨.polynomial 18, [22, 91, 57, 95, 68], ⟨279, true, (371/2000)⟩⟩, ⟨.polynomial 96, [102, 53, 101, 20, 14, 59, 88], ⟨169, true, (166481/1000000)⟩⟩]
def state41 : List Endpoint := [⟨169, true, (166481/1000000)⟩, ⟨279, true, (371/2000)⟩, ⟨179, true, (20749/200000)⟩, ⟨478, true, (87711/500000)⟩, ⟨17, true, (53163/250000)⟩, ⟨16, true, (103427/500000)⟩, ⟨357, true, (195571/1000000)⟩, ⟨45, true, (267149/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 20, [106, 4, 101, 29, 105, 113, 75], ⟨47, true, (57793/250000)⟩⟩, ⟨.polynomial 63, [24, 62, 22, 38, 49, 108, 90], ⟨126, true, (126/625)⟩⟩, ⟨.polynomial 64, [101, 39, 13, 110, 106, 109, 49], ⟨268, true, (30803/250000)⟩⟩, ⟨.polynomial 92, [59, 106, 111, 51, 117, 16, 68], ⟨26, true, (123577/1000000)⟩⟩, ⟨.polynomial 65, [11, 107, 62, 52, 118, 27, 69], ⟨56, true, (211527/1000000)⟩⟩, ⟨.polynomial 85, [119, 31, 43, 53, 4, 108, 70], ⟨67, true, (19703/125000)⟩⟩, ⟨.polynomial 66, [120, 21, 39, 54, 61, 109, 71], ⟨69, true, (151329/500000)⟩⟩, ⟨.polynomial 67, [56, 22, 21, 20, 31, 23, 72], ⟨289, true, (129167/250000)⟩⟩]
def state42 : List Endpoint := [⟨289, true, (129167/250000)⟩, ⟨69, true, (151329/500000)⟩, ⟨67, true, (19703/125000)⟩, ⟨56, true, (211527/1000000)⟩, ⟨26, true, (123577/1000000)⟩, ⟨268, true, (30803/250000)⟩, ⟨126, true, (126/625)⟩, ⟨47, true, (57793/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 97, [30, 110, 22, 20, 63, 44, 90], ⟨346, true, (5197/31250)⟩⟩, ⟨.polynomial 69, [61, 111, 116, 26, 117, 60, 90], ⟨456, true, (19377/125000)⟩⟩, ⟨.polynomial 93, [58, 43, 25, 124, 122, 1, 98], ⟨146, true, (232669/1000000)⟩⟩, ⟨.polynomial 94, [33, 106, 25, 124, 64, 111, 97], ⟨578, true, (29289/200000)⟩⟩, ⟨.polynomial 73, [20, 114, 28, 45, 116, 12, 77], ⟨689, true, (103731/500000)⟩⟩, ⟨.polynomial 31, [128, 15, 34, 70, 61, 108, 88], ⟨79, true, (90463/500000)⟩⟩, ⟨.polynomial 32, [37, 107, 30, 109, 25, 16, 83], ⟨379, true, (68523/500000)⟩⟩, ⟨.polynomial 98, [131, 106, 63], ⟨123, true, (268719/1000000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (268719/1000000)⟩, ⟨379, true, (68523/500000)⟩, ⟨79, true, (90463/500000)⟩, ⟨689, true, (103731/500000)⟩, ⟨578, true, (29289/200000)⟩, ⟨146, true, (232669/1000000)⟩, ⟨456, true, (19377/125000)⟩, ⟨346, true, (5197/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨123, true, (268719/1000000)⟩, ⟨379, true, (68523/500000)⟩, ⟨79, true, (90463/500000)⟩, ⟨689, true, (103731/500000)⟩, ⟨578, true, (29289/200000)⟩, ⟨146, true, (232669/1000000)⟩, ⟨456, true, (19377/125000)⟩, ⟨346, true, (5197/31250)⟩, ⟨289, true, (129167/250000)⟩, ⟨69, true, (151329/500000)⟩, ⟨67, true, (19703/125000)⟩, ⟨56, true, (211527/1000000)⟩, ⟨26, true, (123577/1000000)⟩, ⟨268, true, (30803/250000)⟩, ⟨126, true, (126/625)⟩, ⟨47, true, (57793/250000)⟩, ⟨169, true, (166481/1000000)⟩, ⟨279, true, (371/2000)⟩, ⟨179, true, (20749/200000)⟩, ⟨478, true, (87711/500000)⟩, ⟨17, true, (53163/250000)⟩, ⟨16, true, (103427/500000)⟩, ⟨357, true, (195571/1000000)⟩, ⟨356, true, (88749/500000)⟩, ⟨389, true, (29727/125000)⟩, ⟨36, true, (7613/50000)⟩, ⟨138, true, (60303/200000)⟩, ⟨237, true, (346191/1000000)⟩, ⟨48, true, (178881/500000)⟩, ⟨135, true, (360357/500000)⟩, ⟨249, true, (723967/1000000)⟩, ⟨137, true, (92457/250000)⟩, ⟨378, true, (166019/1000000)⟩, ⟨78, true, (204249/500000)⟩, ⟨567, true, (52947/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨124, false, (43057512139/50000000000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 32, 35, 38, 39, 40, 42, 43, 44, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 95, [12, 86, 80], ⟨24, true, (309577/1000000)⟩⟩, ⟨.polynomial 74, [26, 87, 8], ⟨34, true, (102891/250000)⟩⟩, ⟨.polynomial 33, [17, 4, 71], ⟨49, true, (252549/500000)⟩⟩, ⟨.polynomial 34, [88, 23, 71], ⟨15, true, (99663/250000)⟩⟩, ⟨.polynomial 35, [89, 6, 71], ⟨59, true, (183463/500000)⟩⟩, ⟨.polynomial 76, [26, 88, 71], ⟨18, true, (196427/500000)⟩⟩, ⟨.polynomial 77, [89, 15, 9], ⟨89, true, (7539/12500)⟩⟩, ⟨.polynomial 78, [87, 86, 13], ⟨245, true, (42627/125000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (42627/125000)⟩, ⟨89, true, (7539/12500)⟩, ⟨18, true, (196427/500000)⟩, ⟨59, true, (183463/500000)⟩, ⟨15, true, (99663/250000)⟩, ⟨49, true, (252549/500000)⟩, ⟨34, true, (102891/250000)⟩, ⟨24, true, (309577/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [30, 9, 75], ⟨359, true, (425617/1000000)⟩⟩, ⟨.polynomial 40, [84, 83, 25], ⟨139, true, (352481/1000000)⟩⟩, ⟨.polynomial 87, [80, 79, 28], ⟨149, true, (57949/200000)⟩⟩, ⟨.polynomial 42, [30, 80, 76], ⟨489, true, (180711/500000)⟩⟩, ⟨.polynomial 79, [40, 76], ⟨248, true, (177717/1000000)⟩⟩, ⟨.polynomial 46, [9], ⟨13, true, (99663/250000)⟩⟩, ⟨.polynomial 48, [43], ⟨345, false, (139643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [77, 22, 101, 40, 11, 44, 88], ⟨156, true, (361429/1000000)⟩⟩]
def state45 : List Endpoint := [⟨156, true, (361429/1000000)⟩, ⟨345, false, (139643/500000)⟩, ⟨13, true, (99663/250000)⟩, ⟨248, true, (177717/1000000)⟩, ⟨489, true, (180711/500000)⟩, ⟨149, true, (57949/200000)⟩, ⟨139, true, (352481/1000000)⟩, ⟨359, true, (425617/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 90, 25, 41, 44, 92, 4], ⟨468, true, (174279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [77, 91, 26, 42, 50, 49, 82], ⟨678, true, (3921/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [75, 86, 38, 103, 30, 97, 32], ⟨267, true, (113201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [76, 87, 39, 104, 17, 97, 96], ⟨347, true, (231789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [76, 87, 22, 105, 19, 12, 50], ⟨247, true, (5912/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [76, 87, 104, 42, 23, 39, 86], ⟨679, true, (105329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 4, 105, 32, 110, 49, 104], ⟨236, true, (25221/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 28, 37, 103, 105, 99, 49], ⟨368, true, (57759/500000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (57759/500000)⟩, ⟨236, true, (25221/200000)⟩, ⟨679, true, (105329/1000000)⟩, ⟨247, true, (5912/15625)⟩, ⟨347, true, (231789/1000000)⟩, ⟨267, true, (113201/1000000)⟩, ⟨678, true, (3921/25000)⟩, ⟨468, true, (174279/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [75, 93, 41, 3, 75], ⟨279, false, (201839/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [75, 91, 38, 39, 55, 14, 13], ⟨469, true, (17859/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [73, 10, 101, 49, 12, 22], ⟨16, true, (210441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [74, 95, 58, 49, 13, 23], ⟨17, true, (21433/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [75, 96, 59, 50, 13, 65], ⟨347, false, (226673/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 45, 103, 104, 58, 20], ⟨356, true, (22191/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 98, 100, 102, 28, 117, 16], ⟨37, true, (55489/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 49, 100, 101, 117, 4, 40], ⟨67, true, (160859/1000000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (160859/1000000)⟩, ⟨37, true, (55489/125000)⟩, ⟨356, true, (22191/125000)⟩, ⟨347, false, (226673/500000)⟩, ⟨17, true, (21433/100000)⟩, ⟨16, true, (210441/1000000)⟩, ⟨469, true, (17859/50000)⟩, ⟨279, false, (201839/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 50, 101, 102, 60, 26, 25], ⟨78, true, (415943/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [76, 51, 102, 103, 109, 59, 57], ⟨378, true, (166301/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 99, 101, 38, 63, 60, 24], ⟨137, true, (185693/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [75, 100, 102, 39, 5, 11, 109], ⟨367, true, (4319/40000)⟩⟩, ⟨.polynomial 50, [17, 14], ⟨249, true, (36269/50000)⟩⟩, ⟨.polynomial 51, [1, 71], ⟨135, true, (720719/1000000)⟩⟩, ⟨.polynomial 53, [124, 121, 21], ⟨48, true, (360279/1000000)⟩⟩, ⟨.polynomial 54, [124, 11, 107], ⟨15, true, (40033/100000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (40033/100000)⟩, ⟨48, true, (360279/1000000)⟩, ⟨135, true, (720719/1000000)⟩, ⟨249, true, (36269/50000)⟩, ⟨367, true, (4319/40000)⟩, ⟨137, true, (185693/500000)⟩, ⟨378, true, (166301/1000000)⟩, ⟨78, true, (415943/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨15, true, (40033/100000)⟩, ⟨48, true, (360279/1000000)⟩, ⟨135, true, (720719/1000000)⟩, ⟨249, true, (36269/50000)⟩, ⟨367, true, (4319/40000)⟩, ⟨137, true, (185693/500000)⟩, ⟨378, true, (166301/1000000)⟩, ⟨78, true, (415943/1000000)⟩, ⟨67, true, (160859/1000000)⟩, ⟨37, true, (55489/125000)⟩, ⟨356, true, (22191/125000)⟩, ⟨347, false, (226673/500000)⟩, ⟨469, true, (17859/50000)⟩, ⟨279, false, (201839/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨236, true, (25221/200000)⟩, ⟨247, true, (5912/15625)⟩, ⟨347, true, (231789/1000000)⟩, ⟨267, true, (113201/1000000)⟩, ⟨678, true, (3921/25000)⟩, ⟨468, true, (174279/1000000)⟩, ⟨156, true, (361429/1000000)⟩, ⟨13, true, (99663/250000)⟩, ⟨248, true, (177717/1000000)⟩, ⟨489, true, (180711/500000)⟩, ⟨149, true, (57949/200000)⟩, ⟨139, true, (352481/1000000)⟩, ⟨359, true, (425617/1000000)⟩, ⟨245, true, (42627/125000)⟩, ⟨89, true, (7539/12500)⟩, ⟨59, true, (183463/500000)⟩, ⟨49, true, (252549/500000)⟩, ⟨24, true, (309577/1000000)⟩, ⟨123, true, (268719/1000000)⟩, ⟨379, true, (68523/500000)⟩, ⟨456, true, (19377/125000)⟩, ⟨289, true, (129167/250000)⟩, ⟨56, true, (211527/1000000)⟩, ⟨26, true, (123577/1000000)⟩, ⟨268, true, (30803/250000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨239, false, (7359/10000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 41, 46, 48, 51, 52, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 80, [15, 18, 4], ⟨237, true, (347281/1000000)⟩⟩, ⟨.polynomial 89, [19, 40, 20], ⟨278, true, (393253/1000000)⟩⟩, ⟨.polynomial 2, [19, 36, 75], ⟨349, true, (92367/200000)⟩⟩, ⟨.polynomial 58, [82, 17, 73], ⟨138, true, (150759/500000)⟩⟩, ⟨.polynomial 90, [26, 8, 13, 83, 45], ⟨36, true, (77163/500000)⟩⟩, ⟨.polynomial 8, [87, 1, 85, 7, 47], ⟨358, true, (151153/1000000)⟩⟩, ⟨.polynomial 10, [86, 32, 3, 2, 48], ⟨389, true, (119301/500000)⟩⟩, ⟨.polynomial 13, [92, 31, 30, 32, 63], ⟨148, true, (292643/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (292643/1000000)⟩, ⟨389, true, (119301/500000)⟩, ⟨358, true, (151153/1000000)⟩, ⟨36, true, (77163/500000)⟩, ⟨138, true, (150759/500000)⟩, ⟨349, true, (92367/200000)⟩, ⟨278, true, (393253/1000000)⟩, ⟨237, true, (347281/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 82, [99, 85, 8, 90, 60], ⟨45, true, (267803/1000000)⟩⟩, ⟨.polynomial 14, [100, 81, 98, 11, 70], ⟨357, true, (48893/250000)⟩⟩, ⟨.polynomial 62, [32, 31, 10, 89, 62], ⟨16, true, (105311/500000)⟩⟩, ⟨.polynomial 16, [33, 83, 11, 16, 63], ⟨17, true, (8631/40000)⟩⟩, ⟨.polynomial 91, [28, 81, 10, 85, 25], ⟨478, true, (177767/1000000)⟩⟩, ⟨.polynomial 83, [18, 86, 47, 87, 24], ⟨179, true, (1043/10000)⟩⟩, ⟨.polynomial 18, [17, 83, 50, 87, 61], ⟨279, true, (46729/250000)⟩⟩, ⟨.polynomial 96, [94, 45, 93, 15, 41, 52, 80], ⟨169, true, (169499/1000000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (169499/1000000)⟩, ⟨279, true, (46729/250000)⟩, ⟨179, true, (1043/10000)⟩, ⟨478, true, (177767/1000000)⟩, ⟨17, true, (8631/40000)⟩, ⟨16, true, (105311/500000)⟩, ⟨357, true, (48893/250000)⟩, ⟨45, true, (267803/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 20, [98, 4, 93, 25, 97, 105, 68], ⟨47, true, (116651/500000)⟩⟩, ⟨.polynomial 63, [19, 55, 17, 32, 39, 100, 82], ⟨126, true, (205171/1000000)⟩⟩, ⟨.polynomial 92, [50, 97, 102, 40, 108, 51, 60], ⟨26, true, (63007/500000)⟩⟩, ⟨.polynomial 65, [10, 98, 54, 41, 109, 21, 61], ⟨56, true, (213217/1000000)⟩⟩, ⟨.polynomial 66, [110, 46, 32, 42, 51, 99, 62], ⟨69, true, (308107/1000000)⟩⟩, ⟨.polynomial 99, [105, 17, 41, 54, 44, 100, 63], ⟨268, true, (126769/1000000)⟩⟩, ⟨.polynomial 67, [45, 48, 46, 55, 25, 18, 64], ⟨289, true, (262467/500000)⟩⟩, ⟨.polynomial 97, [24, 101, 47, 18, 54, 37, 81], ⟨346, true, (21123/125000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (21123/125000)⟩, ⟨289, true, (262467/500000)⟩, ⟨268, true, (126769/1000000)⟩, ⟨69, true, (308107/1000000)⟩, ⟨56, true, (213217/1000000)⟩, ⟨26, true, (63007/500000)⟩, ⟨126, true, (205171/1000000)⟩, ⟨47, true, (116651/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 69, [52, 102, 107, 21, 108, 51, 81], ⟨456, true, (9703/62500)⟩⟩, ⟨.polynomial 94, [26, 96, 49, 114, 54, 101, 87], ⟨578, true, (4649/31250)⟩⟩, ⟨.polynomial 73, [18, 104, 22, 38, 106, 10, 68], ⟨689, true, (208981/1000000)⟩⟩, ⟨.polynomial 31, [118, 13, 27, 61, 49, 98, 79], ⟨79, true, (91361/500000)⟩⟩, ⟨.polynomial 32, [30, 97, 24, 99, 22, 14, 74], ⟨379, true, (137151/1000000)⟩⟩, ⟨.polynomial 98, [121, 96, 51], ⟨123, true, (6871/25000)⟩⟩, ⟨.polynomial 95, [11, 120, 114], ⟨24, true, (156007/500000)⟩⟩, ⟨.polynomial 74, [26, 121, 7], ⟨34, true, (41631/100000)⟩⟩]
def state52 : List Endpoint := [⟨34, true, (41631/100000)⟩, ⟨24, true, (156007/500000)⟩, ⟨123, true, (6871/25000)⟩, ⟨379, true, (137151/1000000)⟩, ⟨79, true, (91361/500000)⟩, ⟨689, true, (208981/1000000)⟩, ⟨578, true, (4649/31250)⟩, ⟨456, true, (9703/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨34, true, (41631/100000)⟩, ⟨24, true, (156007/500000)⟩, ⟨123, true, (6871/25000)⟩, ⟨379, true, (137151/1000000)⟩, ⟨79, true, (91361/500000)⟩, ⟨689, true, (208981/1000000)⟩, ⟨578, true, (4649/31250)⟩, ⟨456, true, (9703/62500)⟩, ⟨346, true, (21123/125000)⟩, ⟨289, true, (262467/500000)⟩, ⟨268, true, (126769/1000000)⟩, ⟨69, true, (308107/1000000)⟩, ⟨56, true, (213217/1000000)⟩, ⟨26, true, (63007/500000)⟩, ⟨126, true, (205171/1000000)⟩, ⟨47, true, (116651/500000)⟩, ⟨169, true, (169499/1000000)⟩, ⟨279, true, (46729/250000)⟩, ⟨179, true, (1043/10000)⟩, ⟨478, true, (177767/1000000)⟩, ⟨17, true, (8631/40000)⟩, ⟨16, true, (105311/500000)⟩, ⟨357, true, (48893/250000)⟩, ⟨389, true, (119301/500000)⟩, ⟨36, true, (77163/500000)⟩, ⟨138, true, (150759/500000)⟩, ⟨237, true, (347281/1000000)⟩, ⟨48, true, (360279/1000000)⟩, ⟨135, true, (720719/1000000)⟩, ⟨249, true, (36269/50000)⟩, ⟨137, true, (185693/500000)⟩, ⟨378, true, (166301/1000000)⟩, ⟨78, true, (415943/1000000)⟩, ⟨67, true, (160859/1000000)⟩, ⟨356, true, (22191/125000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 31, 33, 34, 35, 37, 38, 39, 40, 42, 46, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [15, 4, 68], ⟨49, true, (15907/31250)⟩⟩, ⟨.polynomial 34, [85, 21, 68], ⟨15, true, (16071/40000)⟩⟩, ⟨.polynomial 35, [86, 6, 68], ⟨59, true, (184361/500000)⟩⟩, ⟨.polynomial 76, [24, 85, 68], ⟨18, true, (198311/500000)⟩⟩, ⟨.polynomial 77, [86, 15, 9], ⟨89, true, (76261/125000)⟩⟩, ⟨.polynomial 78, [84, 83, 12], ⟨245, true, (5332/15625)⟩⟩, ⟨.polynomial 39, [28, 9, 72], ⟨359, true, (425723/1000000)⟩⟩, ⟨.polynomial 40, [81, 80, 23], ⟨139, true, (355499/1000000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (355499/1000000)⟩, ⟨359, true, (425723/1000000)⟩, ⟨245, true, (5332/15625)⟩, ⟨89, true, (76261/125000)⟩, ⟨18, true, (198311/500000)⟩, ⟨59, true, (184361/500000)⟩, ⟨15, true, (16071/40000)⟩, ⟨49, true, (15907/31250)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 87, [77, 76, 26], ⟨149, true, (2903/10000)⟩⟩, ⟨.polynomial 42, [28, 77, 73], ⟨489, true, (363767/1000000)⟩⟩, ⟨.polynomial 43, [16, 76, 74], ⟨589, true, (20923/62500)⟩⟩, ⟨.polynomial 79, [38, 74], ⟨248, true, (22371/125000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (16071/40000)⟩⟩, ⟨.polynomial 48, [41], ⟨345, false, (279281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 22, 99, 38, 12, 42, 86], ⟨156, true, (362577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 23, 100, 39, 99, 37, 86], ⟨567, true, (21179/200000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (21179/200000)⟩, ⟨156, true, (362577/1000000)⟩, ⟨345, false, (279281/1000000)⟩, ⟨13, true, (16071/40000)⟩, ⟨248, true, (22371/125000)⟩, ⟨589, true, (20923/62500)⟩, ⟨489, true, (363767/1000000)⟩, ⟨149, true, (2903/10000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 89, 27, 40, 43, 91, 6], ⟨468, true, (175707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 90, 28, 41, 49, 48, 81], ⟨678, true, (158301/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 85, 38, 102, 31, 96, 32], ⟨267, true, (114073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 86, 39, 103, 19, 96, 95], ⟨347, true, (116239/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [75, 86, 24, 104, 21, 14, 49], ⟨247, true, (190059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [75, 86, 103, 42, 25, 39, 85], ⟨679, true, (105623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 4, 104, 55, 109, 48, 103], ⟨236, true, (126247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [75, 91, 40, 2, 75], ⟨279, false, (50241/125000)⟩⟩]
def state55 : List Endpoint := [⟨279, false, (50241/125000)⟩, ⟨236, true, (126247/1000000)⟩, ⟨679, true, (105623/1000000)⟩, ⟨247, true, (190059/500000)⟩, ⟨347, true, (116239/500000)⟩, ⟨267, true, (114073/1000000)⟩, ⟨678, true, (158301/1000000)⟩, ⟨468, true, (175707/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [75, 89, 34, 38, 53, 15, 14], ⟨469, true, (358599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [73, 10, 99, 59, 12, 23], ⟨16, true, (1701/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [74, 93, 56, 48, 13, 24], ⟨17, true, (6773/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [75, 94, 57, 49, 13, 65], ⟨347, false, (90509/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 44, 101, 102, 56, 21], ⟨356, true, (35509/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [75, 96, 98, 100, 29, 115, 16], ⟨37, true, (446753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 48, 98, 99, 115, 4, 41], ⟨67, true, (162443/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 49, 99, 100, 58, 27, 26], ⟨78, true, (419643/1000000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (419643/1000000)⟩, ⟨67, true, (162443/1000000)⟩, ⟨37, true, (446753/1000000)⟩, ⟨356, true, (35509/200000)⟩, ⟨347, false, (90509/200000)⟩, ⟨17, true, (6773/31250)⟩, ⟨16, true, (1701/8000)⟩, ⟨469, true, (358599/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [76, 50, 100, 101, 107, 57, 55], ⟨378, true, (33293/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 97, 99, 39, 61, 58, 25], ⟨137, true, (186121/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [75, 98, 100, 40, 5, 69, 107], ⟨367, true, (107977/1000000)⟩⟩, ⟨.polynomial 50, [16, 13], ⟨249, true, (363273/500000)⟩⟩, ⟨.polynomial 51, [1, 20], ⟨135, true, (360361/500000)⟩⟩, ⟨.polynomial 53, [122, 119, 20], ⟨48, true, (361707/1000000)⟩⟩, ⟨.polynomial 54, [122, 11, 105], ⟨15, true, (25171/62500)⟩⟩, ⟨.polynomial 80, [16, 20, 4], ⟨237, true, (348297/1000000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (348297/1000000)⟩, ⟨15, true, (25171/62500)⟩, ⟨48, true, (361707/1000000)⟩, ⟨135, true, (360361/500000)⟩, ⟨249, true, (363273/500000)⟩, ⟨367, true, (107977/1000000)⟩, ⟨137, true, (186121/500000)⟩, ⟨378, true, (33293/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨237, true, (348297/1000000)⟩, ⟨15, true, (25171/62500)⟩, ⟨48, true, (361707/1000000)⟩, ⟨135, true, (360361/500000)⟩, ⟨249, true, (363273/500000)⟩, ⟨367, true, (107977/1000000)⟩, ⟨137, true, (186121/500000)⟩, ⟨378, true, (33293/200000)⟩, ⟨78, true, (419643/1000000)⟩, ⟨67, true, (162443/1000000)⟩, ⟨37, true, (446753/1000000)⟩, ⟨356, true, (35509/200000)⟩, ⟨347, false, (90509/200000)⟩, ⟨469, true, (358599/1000000)⟩, ⟨279, false, (50241/125000)⟩, ⟨236, true, (126247/1000000)⟩, ⟨247, true, (190059/500000)⟩, ⟨347, true, (116239/500000)⟩, ⟨267, true, (114073/1000000)⟩, ⟨678, true, (158301/1000000)⟩, ⟨468, true, (175707/1000000)⟩, ⟨567, true, (21179/200000)⟩, ⟨156, true, (362577/1000000)⟩, ⟨13, true, (16071/40000)⟩, ⟨248, true, (22371/125000)⟩, ⟨589, true, (20923/62500)⟩, ⟨489, true, (363767/1000000)⟩, ⟨149, true, (2903/10000)⟩, ⟨139, true, (355499/1000000)⟩, ⟨245, true, (5332/15625)⟩, ⟨89, true, (76261/125000)⟩, ⟨59, true, (184361/500000)⟩, ⟨49, true, (15907/31250)⟩, ⟨24, true, (156007/500000)⟩, ⟨123, true, (6871/25000)⟩, ⟨379, true, (137151/1000000)⟩, ⟨456, true, (9703/62500)⟩, ⟨289, true, (262467/500000)⟩, ⟨268, true, (126769/1000000)⟩, ⟨56, true, (213217/1000000)⟩, ⟨26, true, (63007/500000)⟩, ⟨357, true, (48893/250000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 41, 42, 43, 47, 49, 50, 52, 53, 62, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 89, [18, 38, 19], ⟨278, true, (399143/1000000)⟩⟩, ⟨.polynomial 2, [18, 36, 77], ⟨349, true, (462629/1000000)⟩⟩, ⟨.polynomial 90, [25, 7, 12, 84, 47], ⟨36, true, (38857/250000)⟩⟩, ⟨.polynomial 8, [88, 45, 86, 6, 49], ⟨358, true, (75577/500000)⟩⟩, ⟨.polynomial 10, [87, 32, 2, 46, 50], ⟨389, true, (239323/1000000)⟩⟩, ⟨.polynomial 13, [93, 31, 29, 32, 65], ⟨148, true, (294687/1000000)⟩⟩, ⟨.polynomial 82, [100, 86, 7, 91, 62], ⟨45, true, (8381/31250)⟩⟩, ⟨.polynomial 62, [30, 29, 8, 89, 63], ⟨16, true, (212729/1000000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (212729/1000000)⟩, ⟨45, true, (8381/31250)⟩, ⟨148, true, (294687/1000000)⟩, ⟨389, true, (239323/1000000)⟩, ⟨358, true, (75577/500000)⟩, ⟨36, true, (38857/250000)⟩, ⟨349, true, (462629/1000000)⟩, ⟨278, true, (399143/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 16, [31, 83, 9, 14, 64], ⟨17, true, (217551/1000000)⟩⟩, ⟨.polynomial 91, [25, 81, 8, 85, 23], ⟨478, true, (180309/1000000)⟩⟩, ⟨.polynomial 83, [16, 86, 45, 87, 22], ⟨179, true, (52341/500000)⟩⟩, ⟨.polynomial 18, [15, 83, 48, 87, 62], ⟨279, true, (11771/62500)⟩⟩, ⟨.polynomial 96, [94, 43, 93, 13, 40, 51, 80], ⟨169, true, (2678/15625)⟩⟩, ⟨.polynomial 20, [98, 4, 93, 23, 97, 105, 69], ⟨47, true, (23451/100000)⟩⟩, ⟨.polynomial 63, [17, 54, 15, 29, 37, 100, 82], ⟨126, true, (6499/31250)⟩⟩, ⟨.polynomial 92, [48, 97, 102, 38, 108, 49, 61], ⟨26, true, (797/6250)⟩⟩]
def state59 : List Endpoint := [⟨26, true, (797/6250)⟩, ⟨126, true, (6499/31250)⟩, ⟨47, true, (23451/100000)⟩, ⟨169, true, (2678/15625)⟩, ⟨279, true, (11771/62500)⟩, ⟨179, true, (52341/500000)⟩, ⟨478, true, (180309/1000000)⟩, ⟨17, true, (217551/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [9, 98, 52, 39, 109, 19, 62], ⟨56, true, (214069/1000000)⟩⟩, ⟨.polynomial 66, [110, 45, 30, 40, 49, 99, 63], ⟨69, true, (15567/50000)⟩⟩, ⟨.polynomial 99, [105, 60, 38, 52, 42, 100, 64], ⟨268, true, (64477/500000)⟩⟩, ⟨.polynomial 67, [43, 47, 45, 53, 23, 61, 65], ⟨289, true, (106149/200000)⟩⟩, ⟨.polynomial 97, [22, 101, 46, 17, 52, 63, 81], ⟨346, true, (5329/31250)⟩⟩, ⟨.polynomial 94, [23, 95, 47, 113, 51, 100, 86], ⟨578, true, (74987/500000)⟩⟩, ⟨.polynomial 73, [16, 103, 64, 35, 105, 9, 68], ⟨689, true, (105041/500000)⟩⟩, ⟨.polynomial 31, [117, 12, 24, 58, 46, 97, 79], ⟨79, true, (18377/100000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (18377/100000)⟩, ⟨689, true, (105041/500000)⟩, ⟨578, true, (74987/500000)⟩, ⟨346, true, (5329/31250)⟩, ⟨289, true, (106149/200000)⟩, ⟨268, true, (64477/500000)⟩, ⟨69, true, (15567/50000)⟩, ⟨56, true, (214069/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 32, [27, 96, 66, 98, 20, 13, 74], ⟨379, true, (137223/1000000)⟩⟩, ⟨.polynomial 100, [54, 2, 111, 51, 112, 50, 83], ⟨456, true, (156167/1000000)⟩⟩, ⟨.polynomial 98, [121, 96, 49], ⟨123, true, (277963/1000000)⟩⟩, ⟨.polynomial 95, [11, 120, 114], ⟨24, true, (3919/12500)⟩⟩, ⟨.polynomial 74, [25, 121, 7], ⟨34, true, (104739/250000)⟩⟩, ⟨.polynomial 33, [15, 5, 105], ⟨49, true, (6391/12500)⟩⟩, ⟨.polynomial 34, [122, 21, 105], ⟨15, true, (403551/1000000)⟩⟩, ⟨.polynomial 35, [123, 7, 105], ⟨59, true, (36977/100000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (36977/100000)⟩, ⟨15, true, (403551/1000000)⟩, ⟨49, true, (6391/12500)⟩, ⟨34, true, (104739/250000)⟩, ⟨24, true, (3919/12500)⟩, ⟨123, true, (277963/1000000)⟩, ⟨456, true, (156167/1000000)⟩, ⟨379, true, (137223/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨59, true, (36977/100000)⟩, ⟨15, true, (403551/1000000)⟩, ⟨49, true, (6391/12500)⟩, ⟨34, true, (104739/250000)⟩, ⟨24, true, (3919/12500)⟩, ⟨123, true, (277963/1000000)⟩, ⟨456, true, (156167/1000000)⟩, ⟨379, true, (137223/1000000)⟩, ⟨79, true, (18377/100000)⟩, ⟨689, true, (105041/500000)⟩, ⟨578, true, (74987/500000)⟩, ⟨346, true, (5329/31250)⟩, ⟨289, true, (106149/200000)⟩, ⟨268, true, (64477/500000)⟩, ⟨69, true, (15567/50000)⟩, ⟨56, true, (214069/1000000)⟩, ⟨26, true, (797/6250)⟩, ⟨126, true, (6499/31250)⟩, ⟨169, true, (2678/15625)⟩, ⟨279, true, (11771/62500)⟩, ⟨179, true, (52341/500000)⟩, ⟨478, true, (180309/1000000)⟩, ⟨17, true, (217551/1000000)⟩, ⟨16, true, (212729/1000000)⟩, ⟨389, true, (239323/1000000)⟩, ⟨36, true, (38857/250000)⟩, ⟨237, true, (348297/1000000)⟩, ⟨48, true, (361707/1000000)⟩, ⟨135, true, (360361/500000)⟩, ⟨249, true, (363273/500000)⟩, ⟨137, true, (186121/500000)⟩, ⟨378, true, (33293/200000)⟩, ⟨78, true, (419643/1000000)⟩, ⟨67, true, (162443/1000000)⟩, ⟨356, true, (35509/200000)⟩, ⟨567, true, (21179/200000)⟩, ⟨357, true, (48893/250000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨145, false, (12375369147/25000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨18, false, (744273/1000000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 29, 32, 34, 35, 36, 38, 39, 40, 41, 43, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [23, 85, 68], ⟨18, true, (398729/1000000)⟩⟩, ⟨.polynomial 77, [86, 15, 10], ⟨89, true, (307211/500000)⟩⟩, ⟨.polynomial 78, [84, 83, 8], ⟨245, true, (342167/1000000)⟩⟩, ⟨.polynomial 39, [39, 10, 72], ⟨359, true, (85159/200000)⟩⟩, ⟨.polynomial 40, [81, 80, 22], ⟨139, true, (22337/62500)⟩⟩, ⟨.polynomial 87, [77, 76, 25], ⟨149, true, (145341/500000)⟩⟩, ⟨.polynomial 42, [27, 77, 73], ⟨489, true, (366309/1000000)⟩⟩, ⟨.polynomial 43, [17, 76, 74], ⟨589, true, (167987/500000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (167987/500000)⟩, ⟨489, true, (366309/1000000)⟩, ⟨149, true, (145341/500000)⟩, ⟨139, true, (22337/62500)⟩, ⟨359, true, (85159/200000)⟩, ⟨245, true, (342167/1000000)⟩, ⟨89, true, (307211/500000)⟩, ⟨18, true, (398729/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 79, [35, 74], ⟨248, true, (179677/1000000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (403551/1000000)⟩⟩, ⟨.polynomial 48, [38], ⟨345, false, (139639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 22, 99, 36, 12, 39, 86], ⟨156, true, (363243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 88, 26, 37, 39, 90, 5], ⟨468, true, (44183/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 89, 27, 38, 45, 44, 80], ⟨678, true, (31817/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 84, 36, 101, 30, 95, 31], ⟨267, true, (57349/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [74, 85, 37, 102, 18, 95, 94], ⟨347, true, (116431/500000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (116431/500000)⟩, ⟨267, true, (57349/500000)⟩, ⟨678, true, (31817/200000)⟩, ⟨468, true, (44183/250000)⟩, ⟨156, true, (363243/1000000)⟩, ⟨345, false, (139639/500000)⟩, ⟨13, true, (403551/1000000)⟩, ⟨248, true, (179677/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 85, 24, 103, 20, 13, 45], ⟨247, true, (190727/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [74, 85, 102, 40, 25, 37, 84], ⟨679, true, (105801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 4, 103, 51, 108, 44, 102], ⟨236, true, (6319/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [74, 90, 38, 2, 74], ⟨279, false, (25037/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 88, 33, 37, 49, 14, 13], ⟨469, true, (89969/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [72, 9, 98, 55, 11, 22], ⟨16, true, (213877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [73, 92, 52, 58, 12, 23], ⟨17, true, (13631/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [74, 93, 53, 59, 12, 64], ⟨347, false, (56513/125000)⟩⟩]
def state64 : List Endpoint := [⟨347, false, (56513/125000)⟩, ⟨17, true, (13631/62500)⟩, ⟨16, true, (213877/1000000)⟩, ⟨469, true, (89969/250000)⟩, ⟨279, false, (25037/62500)⟩, ⟨236, true, (6319/50000)⟩, ⟨679, true, (105801/1000000)⟩, ⟨247, true, (190727/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [73, 94, 96, 98, 27, 113, 14], ⟨37, true, (448359/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [72, 45, 96, 97, 113, 3, 39], ⟨67, true, (163373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 46, 97, 98, 53, 25, 24], ⟨78, true, (84363/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 47, 98, 99, 105, 64, 51], ⟨378, true, (83307/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [74, 95, 99, 49, 39, 66, 104], ⟨367, true, (13507/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 96, 98, 39, 57, 66, 24], ⟨137, true, (11649/31250)⟩⟩, ⟨.polynomial 50, [15, 12], ⟨249, true, (727349/1000000)⟩⟩, ⟨.polynomial 51, [2, 66], ⟨135, true, (720801/1000000)⟩⟩]
def state65 : List Endpoint := [⟨135, true, (720801/1000000)⟩, ⟨249, true, (727349/1000000)⟩, ⟨137, true, (11649/31250)⟩, ⟨367, true, (13507/125000)⟩, ⟨378, true, (83307/500000)⟩, ⟨78, true, (84363/200000)⟩, ⟨67, true, (163373/1000000)⟩, ⟨37, true, (448359/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨135, true, (720801/1000000)⟩, ⟨249, true, (727349/1000000)⟩, ⟨137, true, (11649/31250)⟩, ⟨367, true, (13507/125000)⟩, ⟨378, true, (83307/500000)⟩, ⟨78, true, (84363/200000)⟩, ⟨67, true, (163373/1000000)⟩, ⟨37, true, (448359/1000000)⟩, ⟨347, false, (56513/125000)⟩, ⟨17, true, (13631/62500)⟩, ⟨469, true, (89969/250000)⟩, ⟨279, false, (25037/62500)⟩, ⟨236, true, (6319/50000)⟩, ⟨247, true, (190727/500000)⟩, ⟨347, true, (116431/500000)⟩, ⟨267, true, (57349/500000)⟩, ⟨678, true, (31817/200000)⟩, ⟨468, true, (44183/250000)⟩, ⟨156, true, (363243/1000000)⟩, ⟨13, true, (403551/1000000)⟩, ⟨248, true, (179677/1000000)⟩, ⟨589, true, (167987/500000)⟩, ⟨489, true, (366309/1000000)⟩, ⟨149, true, (145341/500000)⟩, ⟨139, true, (22337/62500)⟩, ⟨359, true, (85159/200000)⟩, ⟨245, true, (342167/1000000)⟩, ⟨89, true, (307211/500000)⟩, ⟨59, true, (36977/100000)⟩, ⟨49, true, (6391/12500)⟩, ⟨24, true, (3919/12500)⟩, ⟨123, true, (277963/1000000)⟩, ⟨456, true, (156167/1000000)⟩, ⟨379, true, (137223/1000000)⟩, ⟨289, true, (106149/200000)⟩, ⟨268, true, (64477/500000)⟩, ⟨56, true, (214069/1000000)⟩, ⟨26, true, (797/6250)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨139, false, (60051793761/100000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12624630853/25000000000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 44, 45, 47, 48, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [87, 84, 17], ⟨48, true, (90683/250000)⟩⟩, ⟨.polynomial 54, [87, 10, 70], ⟨15, true, (6314/15625)⟩⟩, ⟨.polynomial 80, [14, 17, 5], ⟨237, true, (174567/500000)⟩⟩, ⟨.polynomial 89, [18, 38, 19], ⟨278, true, (402737/1000000)⟩⟩, ⟨.polynomial 2, [18, 37, 74], ⟨349, true, (92617/200000)⟩⟩, ⟨.polynomial 90, [24, 8, 12, 81, 46], ⟨36, true, (156111/1000000)⟩⟩, ⟨.polynomial 8, [85, 44, 83, 6, 48], ⟨358, true, (37791/250000)⟩⟩, ⟨.polynomial 10, [84, 31, 2, 45, 49], ⟨389, true, (119879/500000)⟩⟩]
def state66 : List Endpoint := [⟨389, true, (119879/500000)⟩, ⟨358, true, (37791/250000)⟩, ⟨36, true, (156111/1000000)⟩, ⟨349, true, (92617/200000)⟩, ⟨278, true, (402737/1000000)⟩, ⟨237, true, (174567/500000)⟩, ⟨15, true, (6314/15625)⟩, ⟨48, true, (90683/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 11, [8, 83, 33, 84, 58], ⟨356, true, (177569/1000000)⟩⟩, ⟨.polynomial 13, [91, 31, 29, 32, 64], ⟨148, true, (59329/200000)⟩⟩, ⟨.polynomial 82, [98, 84, 8, 89, 61], ⟨45, true, (268411/1000000)⟩⟩, ⟨.polynomial 14, [99, 80, 97, 11, 69], ⟨357, true, (3056/15625)⟩⟩, ⟨.polynomial 62, [31, 30, 10, 88, 63], ⟨16, true, (13371/62500)⟩⟩, ⟨.polynomial 16, [32, 82, 11, 15, 64], ⟨17, true, (109289/500000)⟩⟩, ⟨.polynomial 91, [27, 80, 10, 84, 25], ⟨478, true, (91027/500000)⟩⟩, ⟨.polynomial 83, [17, 85, 48, 86, 23], ⟨179, true, (104907/1000000)⟩⟩]
def state67 : List Endpoint := [⟨179, true, (104907/1000000)⟩, ⟨478, true, (91027/500000)⟩, ⟨17, true, (109289/500000)⟩, ⟨16, true, (13371/62500)⟩, ⟨357, true, (3056/15625)⟩, ⟨45, true, (268411/1000000)⟩, ⟨148, true, (59329/200000)⟩, ⟨356, true, (177569/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 18, [17, 82, 50, 86, 63], ⟨279, true, (189331/1000000)⟩⟩, ⟨.polynomial 96, [93, 45, 92, 15, 41, 53, 79], ⟨169, true, (6899/40000)⟩⟩, ⟨.polynomial 20, [97, 4, 92, 25, 96, 104, 69], ⟨47, true, (58799/250000)⟩⟩, ⟨.polynomial 63, [19, 56, 17, 31, 38, 99, 81], ⟨126, true, (104847/500000)⟩⟩, ⟨.polynomial 92, [50, 96, 101, 39, 107, 51, 62], ⟨26, true, (64173/500000)⟩⟩, ⟨.polynomial 65, [10, 97, 53, 40, 108, 21, 63], ⟨56, true, (53751/250000)⟩⟩, ⟨.polynomial 66, [109, 46, 32, 41, 51, 98, 64], ⟨69, true, (156737/500000)⟩⟩, ⟨.polynomial 99, [104, 61, 40, 54, 43, 99, 65], ⟨268, true, (65101/500000)⟩⟩]
def state68 : List Endpoint := [⟨268, true, (65101/500000)⟩, ⟨69, true, (156737/500000)⟩, ⟨56, true, (53751/250000)⟩, ⟨26, true, (64173/500000)⟩, ⟨126, true, (104847/500000)⟩, ⟨47, true, (58799/250000)⟩, ⟨169, true, (6899/40000)⟩, ⟨279, true, (189331/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [44, 48, 46, 55, 25, 62, 66], ⟨289, true, (267229/500000)⟩⟩, ⟨.polynomial 97, [24, 100, 47, 19, 54, 64, 81], ⟨346, true, (85837/500000)⟩⟩, ⟨.polynomial 93, [45, 36, 50, 113, 111, 0, 87], ⟨146, true, (241297/1000000)⟩⟩, ⟨.polynomial 94, [26, 95, 49, 113, 54, 100, 86], ⟨578, true, (150861/1000000)⟩⟩, ⟨.polynomial 73, [18, 103, 66, 38, 105, 10, 70], ⟨689, true, (3297/15625)⟩⟩, ⟨.polynomial 31, [117, 13, 27, 62, 48, 97, 80], ⟨79, true, (23047/125000)⟩⟩, ⟨.polynomial 32, [30, 96, 68, 98, 23, 14, 76], ⟨379, true, (5491/40000)⟩⟩, ⟨.polynomial 100, [57, 2, 111, 53, 112, 52, 84], ⟨456, true, (39287/250000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (39287/250000)⟩, ⟨379, true, (5491/40000)⟩, ⟨79, true, (23047/125000)⟩, ⟨689, true, (3297/15625)⟩, ⟨578, true, (150861/1000000)⟩, ⟨146, true, (241297/1000000)⟩, ⟨346, true, (85837/500000)⟩, ⟨289, true, (267229/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨456, true, (39287/250000)⟩, ⟨379, true, (5491/40000)⟩, ⟨79, true, (23047/125000)⟩, ⟨689, true, (3297/15625)⟩, ⟨578, true, (150861/1000000)⟩, ⟨146, true, (241297/1000000)⟩, ⟨346, true, (85837/500000)⟩, ⟨289, true, (267229/500000)⟩, ⟨268, true, (65101/500000)⟩, ⟨69, true, (156737/500000)⟩, ⟨56, true, (53751/250000)⟩, ⟨26, true, (64173/500000)⟩, ⟨126, true, (104847/500000)⟩, ⟨47, true, (58799/250000)⟩, ⟨169, true, (6899/40000)⟩, ⟨279, true, (189331/1000000)⟩, ⟨179, true, (104907/1000000)⟩, ⟨478, true, (91027/500000)⟩, ⟨17, true, (109289/500000)⟩, ⟨16, true, (13371/62500)⟩, ⟨357, true, (3056/15625)⟩, ⟨356, true, (177569/1000000)⟩, ⟨389, true, (119879/500000)⟩, ⟨36, true, (156111/1000000)⟩, ⟨237, true, (174567/500000)⟩, ⟨48, true, (90683/250000)⟩, ⟨135, true, (720801/1000000)⟩, ⟨249, true, (727349/1000000)⟩, ⟨137, true, (11649/31250)⟩, ⟨378, true, (83307/500000)⟩, ⟨78, true, (84363/200000)⟩, ⟨67, true, (163373/1000000)⟩, ⟨13, true, (403551/1000000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨149, false, (22414066029/50000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 31, 32, 33, 34, 36, 37, 38, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [82, 58, 32], ⟨123, true, (279739/1000000)⟩⟩, ⟨.polynomial 95, [12, 81, 75], ⟨24, true, (157173/500000)⟩⟩, ⟨.polynomial 74, [25, 82, 8], ⟨34, true, (84157/200000)⟩⟩, ⟨.polynomial 33, [16, 5, 67], ⟨49, true, (128143/250000)⟩⟩, ⟨.polynomial 34, [83, 22, 67], ⟨15, true, (202289/500000)⟩⟩, ⟨.polynomial 35, [84, 7, 67], ⟨59, true, (46297/125000)⟩⟩, ⟨.polynomial 76, [25, 83, 67], ⟨18, true, (6249/15625)⟩⟩, ⟨.polynomial 77, [84, 16, 10], ⟨89, true, (308741/500000)⟩⟩]
def state70 : List Endpoint := [⟨89, true, (308741/500000)⟩, ⟨18, true, (6249/15625)⟩, ⟨59, true, (46297/125000)⟩, ⟨15, true, (202289/500000)⟩, ⟨49, true, (128143/250000)⟩, ⟨34, true, (84157/200000)⟩, ⟨24, true, (157173/500000)⟩, ⟨123, true, (279739/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 78, [82, 81, 8], ⟨245, true, (85787/250000)⟩⟩, ⟨.polynomial 101, [15, 79, 14], ⟨134, true, (505971/1000000)⟩⟩, ⟨.polynomial 40, [80, 79, 24], ⟨139, true, (14339/40000)⟩⟩, ⟨.polynomial 87, [76, 75, 27], ⟨149, true, (290907/1000000)⟩⟩, ⟨.polynomial 42, [29, 76, 72], ⟨489, true, (184027/500000)⟩⟩, ⟨.polynomial 43, [17, 75, 73], ⟨589, true, (336861/1000000)⟩⟩, ⟨.polynomial 79, [39, 73], ⟨248, true, (90093/500000)⟩⟩, ⟨.polynomial 46, [10], ⟨13, true, (202289/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (202289/500000)⟩, ⟨248, true, (90093/500000)⟩, ⟨589, true, (336861/1000000)⟩, ⟨489, true, (184027/500000)⟩, ⟨149, true, (290907/1000000)⟩, ⟨139, true, (14339/40000)⟩, ⟨134, true, (505971/1000000)⟩, ⟨245, true, (85787/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 47, [6], ⟨145, false, (494029/1000000)⟩⟩, ⟨.polynomial 48, [43], ⟨345, false, (279199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 24, 98, 41, 13, 44, 86], ⟨156, true, (90921/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 25, 99, 42, 98, 39, 86], ⟨567, true, (13237/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 89, 29, 43, 45, 91, 7], ⟨468, true, (8871/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 90, 30, 44, 51, 50, 81], ⟨678, true, (159589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 85, 40, 101, 33, 95, 34], ⟨267, true, (28767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [74, 85, 25, 102, 21, 14, 50], ⟨247, true, (382349/1000000)⟩⟩]
def state72 : List Endpoint := [⟨247, true, (382349/1000000)⟩, ⟨267, true, (28767/250000)⟩, ⟨678, true, (159589/1000000)⟩, ⟨468, true, (8871/50000)⟩, ⟨567, true, (13237/125000)⟩, ⟨156, true, (90921/250000)⟩, ⟨345, false, (279199/1000000)⟩, ⟨145, false, (494029/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [59, 2, 101, 55, 106, 48, 100], ⟨236, true, (12649/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [74, 89, 40, 1, 74], ⟨279, false, (399697/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 87, 34, 38, 53, 14, 13], ⟨469, true, (4509/12500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [75, 88, 35, 39, 42, 43, 87], ⟨679, true, (26481/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [73, 9, 98, 49, 12, 23], ⟨16, true, (214629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [74, 92, 57, 49, 13, 24], ⟨17, true, (109449/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [75, 93, 58, 50, 12, 67], ⟨347, false, (2259/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 94, 96, 98, 28, 112, 15], ⟨37, true, (449433/1000000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (449433/1000000)⟩, ⟨347, false, (2259/5000)⟩, ⟨17, true, (109449/500000)⟩, ⟨16, true, (214629/1000000)⟩, ⟨679, true, (26481/250000)⟩, ⟨469, true, (4509/12500)⟩, ⟨279, false, (399697/1000000)⟩, ⟨236, true, (12649/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [75, 48, 96, 97, 112, 3, 41], ⟨67, true, (40993/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [76, 49, 97, 98, 58, 26, 25], ⟨78, true, (4233/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [77, 50, 98, 99, 105, 67, 56], ⟨378, true, (33341/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 95, 99, 52, 41, 69, 104], ⟨367, true, (27057/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [76, 96, 98, 40, 62, 69, 25], ⟨137, true, (373099/1000000)⟩⟩, ⟨.polynomial 50, [14, 9], ⟨249, true, (363921/500000)⟩⟩, ⟨.polynomial 51, [2, 18], ⟨135, true, (360487/500000)⟩⟩, ⟨.polynomial 53, [119, 116, 18], ⟨48, true, (18171/50000)⟩⟩]
def state74 : List Endpoint := [⟨48, true, (18171/50000)⟩, ⟨135, true, (360487/500000)⟩, ⟨249, true, (363921/500000)⟩, ⟨137, true, (373099/1000000)⟩, ⟨367, true, (27057/250000)⟩, ⟨378, true, (33341/200000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (40993/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨48, true, (18171/50000)⟩, ⟨135, true, (360487/500000)⟩, ⟨249, true, (363921/500000)⟩, ⟨137, true, (373099/1000000)⟩, ⟨367, true, (27057/250000)⟩, ⟨378, true, (33341/200000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (40993/250000)⟩, ⟨37, true, (449433/1000000)⟩, ⟨347, false, (2259/5000)⟩, ⟨17, true, (109449/500000)⟩, ⟨469, true, (4509/12500)⟩, ⟨279, false, (399697/1000000)⟩, ⟨236, true, (12649/100000)⟩, ⟨247, true, (382349/1000000)⟩, ⟨267, true, (28767/250000)⟩, ⟨678, true, (159589/1000000)⟩, ⟨468, true, (8871/50000)⟩, ⟨13, true, (202289/500000)⟩, ⟨248, true, (90093/500000)⟩, ⟨589, true, (336861/1000000)⟩, ⟨489, true, (184027/500000)⟩, ⟨149, true, (290907/1000000)⟩, ⟨139, true, (14339/40000)⟩, ⟨134, true, (505971/1000000)⟩, ⟨245, true, (85787/250000)⟩, ⟨89, true, (308741/500000)⟩, ⟨59, true, (46297/125000)⟩, ⟨49, true, (128143/250000)⟩, ⟨24, true, (157173/500000)⟩, ⟨123, true, (279739/1000000)⟩, ⟨456, true, (39287/250000)⟩, ⟨379, true, (5491/40000)⟩, ⟨289, true, (267229/500000)⟩, ⟨268, true, (65101/500000)⟩, ⟨56, true, (53751/250000)⟩, ⟨26, true, (64173/500000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨49, false, (414094552623/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40, 41, 47, 48, 50, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 54, [82, 10, 66], ⟨15, true, (202449/500000)⟩⟩, ⟨.polynomial 80, [14, 16, 5], ⟨237, true, (174893/500000)⟩⟩, ⟨.polynomial 89, [17, 36, 18], ⟨278, true, (404859/1000000)⟩⟩, ⟨.polynomial 90, [21, 7, 11, 76, 43], ⟨36, true, (9789/62500)⟩⟩, ⟨.polynomial 8, [79, 41, 78, 5, 45], ⟨358, true, (75593/500000)⟩⟩, ⟨.polynomial 13, [83, 26, 24, 27, 57], ⟨148, true, (29799/100000)⟩⟩, ⟨.polynomial 82, [90, 77, 5, 81, 54], ⟨45, true, (268541/1000000)⟩⟩, ⟨.polynomial 14, [91, 73, 89, 8, 62], ⟨357, true, (195609/1000000)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (195609/1000000)⟩, ⟨45, true, (268541/1000000)⟩, ⟨148, true, (29799/100000)⟩, ⟨358, true, (75593/500000)⟩, ⟨36, true, (9789/62500)⟩, ⟨278, true, (404859/1000000)⟩, ⟨237, true, (174893/500000)⟩, ⟨15, true, (202449/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 16, [26, 74, 7, 11, 56], ⟨17, true, (27399/125000)⟩⟩, ⟨.polynomial 91, [23, 72, 6, 76, 21], ⟨478, true, (45791/250000)⟩⟩, ⟨.polynomial 83, [13, 77, 42, 78, 19], ⟨179, true, (105057/1000000)⟩⟩, ⟨.polynomial 18, [13, 74, 44, 78, 57], ⟨279, true, (47491/250000)⟩⟩, ⟨.polynomial 96, [85, 39, 84, 11, 35, 47, 71], ⟨169, true, (86643/500000)⟩⟩, ⟨.polynomial 20, [88, 4, 84, 21, 37, 95, 61], ⟨47, true, (943/4000)⟩⟩, ⟨.polynomial 63, [15, 50, 13, 27, 32, 90, 73], ⟨126, true, (52673/250000)⟩⟩, ⟨.polynomial 92, [44, 88, 92, 33, 98, 45, 56], ⟨26, true, (25763/200000)⟩⟩]
def state76 : List Endpoint := [⟨26, true, (25763/200000)⟩, ⟨126, true, (52673/250000)⟩, ⟨47, true, (943/4000)⟩, ⟨169, true, (86643/500000)⟩, ⟨279, true, (47491/250000)⟩, ⟨179, true, (105057/1000000)⟩, ⟨478, true, (45791/250000)⟩, ⟨17, true, (27399/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 65, [9, 89, 47, 34, 99, 17, 57], ⟨56, true, (26977/125000)⟩⟩, ⟨.polynomial 66, [100, 40, 28, 35, 45, 90, 58], ⟨69, true, (157383/500000)⟩⟩, ⟨.polynomial 99, [95, 55, 35, 48, 37, 91, 59], ⟨268, true, (13097/100000)⟩⟩, ⟨.polynomial 67, [38, 42, 40, 49, 21, 56, 60], ⟨289, true, (268383/500000)⟩⟩, ⟨.polynomial 97, [20, 92, 41, 16, 48, 58, 73], ⟨346, true, (86223/500000)⟩⟩, ⟨.polynomial 93, [39, 32, 44, 104, 102, 0, 79], ⟨146, true, (242393/1000000)⟩⟩, ⟨.polynomial 94, [22, 87, 43, 104, 48, 92, 78], ⟨578, true, (75739/500000)⟩⟩, ⟨.polynomial 73, [17, 95, 60, 34, 97, 10, 64], ⟨689, true, (211639/1000000)⟩⟩]
def state77 : List Endpoint := [⟨689, true, (211639/1000000)⟩, ⟨578, true, (75739/500000)⟩, ⟨146, true, (242393/1000000)⟩, ⟨346, true, (86223/500000)⟩, ⟨289, true, (268383/500000)⟩, ⟨268, true, (13097/100000)⟩, ⟨69, true, (157383/500000)⟩, ⟨56, true, (26977/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 31, [108, 13, 23, 56, 42, 89, 72], ⟨79, true, (184749/1000000)⟩⟩, ⟨.polynomial 32, [26, 88, 62, 90, 20, 14, 70], ⟨379, true, (68663/500000)⟩⟩, ⟨.polynomial 100, [51, 2, 102, 47, 103, 46, 76], ⟨456, true, (19739/125000)⟩⟩, ⟨.polynomial 98, [112, 88, 45], ⟨123, true, (140383/500000)⟩⟩, ⟨.polynomial 95, [12, 111, 105], ⟨24, true, (62963/200000)⟩⟩, ⟨.polynomial 74, [25, 112, 8], ⟨34, true, (42207/100000)⟩⟩, ⟨.polynomial 33, [16, 5, 97], ⟨49, true, (513499/1000000)⟩⟩, ⟨.polynomial 34, [113, 22, 97], ⟨15, true, (50649/125000)⟩⟩]
def state78 : List Endpoint := [⟨15, true, (50649/125000)⟩, ⟨49, true, (513499/1000000)⟩, ⟨34, true, (42207/100000)⟩, ⟨24, true, (62963/200000)⟩, ⟨123, true, (140383/500000)⟩, ⟨456, true, (19739/125000)⟩, ⟨379, true, (68663/500000)⟩, ⟨79, true, (184749/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨15, true, (50649/125000)⟩, ⟨49, true, (513499/1000000)⟩, ⟨34, true, (42207/100000)⟩, ⟨24, true, (62963/200000)⟩, ⟨123, true, (140383/500000)⟩, ⟨456, true, (19739/125000)⟩, ⟨379, true, (68663/500000)⟩, ⟨79, true, (184749/1000000)⟩, ⟨578, true, (75739/500000)⟩, ⟨146, true, (242393/1000000)⟩, ⟨346, true, (86223/500000)⟩, ⟨289, true, (268383/500000)⟩, ⟨268, true, (13097/100000)⟩, ⟨69, true, (157383/500000)⟩, ⟨56, true, (26977/125000)⟩, ⟨26, true, (25763/200000)⟩, ⟨126, true, (52673/250000)⟩, ⟨169, true, (86643/500000)⟩, ⟨279, true, (47491/250000)⟩, ⟨179, true, (105057/1000000)⟩, ⟨478, true, (45791/250000)⟩, ⟨17, true, (27399/125000)⟩, ⟨357, true, (195609/1000000)⟩, ⟨36, true, (9789/62500)⟩, ⟨237, true, (174893/500000)⟩, ⟨48, true, (18171/50000)⟩, ⟨135, true, (360487/500000)⟩, ⟨249, true, (363921/500000)⟩, ⟨137, true, (373099/1000000)⟩, ⟨378, true, (33341/200000)⟩, ⟨78, true, (4233/10000)⟩, ⟨67, true, (40993/250000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨78, false, (711267/1000000)⟩, ⟨137, false, (546427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨589, false, (332389551963/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨24, false, (1029651604251/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69573/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 28, 30, 32, 33, 34, 35, 37, 38, 39, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 35, [76, 7, 59], ⟨59, true, (370749/1000000)⟩⟩, ⟨.polynomial 78, [72, 71, 6], ⟨245, true, (42989/125000)⟩⟩, ⟨.polynomial 101, [12, 69, 11], ⟨134, true, (507839/1000000)⟩⟩, ⟨.polynomial 40, [70, 69, 20], ⟨139, true, (179643/500000)⟩⟩, ⟨.polynomial 87, [66, 65, 23], ⟨149, true, (291057/1000000)⟩⟩, ⟨.polynomial 42, [25, 66, 62], ⟨489, true, (92291/250000)⟩⟩, ⟨.polynomial 43, [14, 65, 63], ⟨589, true, (168739/500000)⟩⟩, ⟨.polynomial 79, [32, 63], ⟨248, true, (11283/62500)⟩⟩]
def state79 : List Endpoint := [⟨248, true, (11283/62500)⟩, ⟨589, true, (168739/500000)⟩, ⟨489, true, (92291/250000)⟩, ⟨149, true, (291057/1000000)⟩, ⟨139, true, (179643/500000)⟩, ⟨134, true, (507839/1000000)⟩, ⟨245, true, (42989/125000)⟩, ⟨59, true, (370749/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 46, [8], ⟨13, true, (50649/125000)⟩⟩, ⟨.polynomial 47, [6], ⟨145, false, (492161/1000000)⟩⟩, ⟨.polynomial 48, [36], ⟨345, false, (139513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 21, 88, 34, 87, 33, 75], ⟨567, true, (105899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [64, 78, 25, 35, 37, 80, 6], ⟨468, true, (17789/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [65, 79, 26, 36, 43, 42, 70], ⟨678, true, (79957/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 74, 35, 90, 29, 84, 30], ⟨267, true, (115281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [64, 74, 22, 91, 18, 13, 42], ⟨247, true, (191461/500000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (191461/500000)⟩, ⟨267, true, (115281/1000000)⟩, ⟨678, true, (79957/500000)⟩, ⟨468, true, (17789/100000)⟩, ⟨567, true, (105899/1000000)⟩, ⟨345, false, (139513/500000)⟩, ⟨145, false, (492161/1000000)⟩, ⟨13, true, (50649/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [50, 2, 90, 47, 95, 40, 89], ⟨236, true, (5063/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [64, 78, 35, 1, 64], ⟨279, false, (99781/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 76, 30, 34, 45, 13, 12], ⟨469, true, (361253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [65, 77, 31, 35, 37, 38, 76], ⟨679, true, (6627/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [63, 80, 48, 42, 11, 20], ⟨17, true, (109693/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [64, 81, 49, 43, 10, 57], ⟨347, false, (90311/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 82, 84, 86, 24, 100, 13], ⟨37, true, (112557/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [64, 80, 84, 43, 33, 56, 89], ⟨367, true, (13543/125000)⟩⟩]
def state81 : List Endpoint := [⟨367, true, (13543/125000)⟩, ⟨37, true, (112557/250000)⟩, ⟨347, false, (90311/200000)⟩, ⟨17, true, (109693/500000)⟩, ⟨679, true, (6627/62500)⟩, ⟨469, true, (361253/1000000)⟩, ⟨279, false, (99781/250000)⟩, ⟨236, true, (5063/40000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 81, 83, 32, 50, 56, 20], ⟨137, true, (373361/1000000)⟩⟩, ⟨.polynomial 50, [10, 5], ⟨249, true, (728163/1000000)⟩⟩, ⟨.polynomial 51, [2, 14], ⟨135, true, (721093/1000000)⟩⟩, ⟨.polynomial 53, [104, 101, 14], ⟨48, true, (36389/100000)⟩⟩, ⟨.polynomial 54, [104, 7, 88], ⟨15, true, (202693/500000)⟩⟩, ⟨.polynomial 89, [14, 41, 15], ⟨278, true, (81233/200000)⟩⟩, ⟨.polynomial 90, [21, 6, 7, 97, 65], ⟨36, true, (156967/1000000)⟩⟩, ⟨.polynomial 8, [100, 63, 99, 4, 67], ⟨358, true, (75601/500000)⟩⟩]
def state82 : List Endpoint := [⟨358, true, (75601/500000)⟩, ⟨36, true, (156967/1000000)⟩, ⟨278, true, (81233/200000)⟩, ⟨15, true, (202693/500000)⟩, ⟨48, true, (36389/100000)⟩, ⟨135, true, (721093/1000000)⟩, ⟨249, true, (728163/1000000)⟩, ⟨137, true, (373361/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨358, true, (75601/500000)⟩, ⟨36, true, (156967/1000000)⟩, ⟨278, true, (81233/200000)⟩, ⟨15, true, (202693/500000)⟩, ⟨48, true, (36389/100000)⟩, ⟨135, true, (721093/1000000)⟩, ⟨249, true, (728163/1000000)⟩, ⟨137, true, (373361/1000000)⟩, ⟨347, false, (90311/200000)⟩, ⟨469, true, (361253/1000000)⟩, ⟨279, false, (99781/250000)⟩, ⟨236, true, (5063/40000)⟩, ⟨247, true, (191461/500000)⟩, ⟨468, true, (17789/100000)⟩, ⟨13, true, (50649/125000)⟩, ⟨248, true, (11283/62500)⟩, ⟨589, true, (168739/500000)⟩, ⟨489, true, (92291/250000)⟩, ⟨149, true, (291057/1000000)⟩, ⟨139, true, (179643/500000)⟩, ⟨245, true, (42989/125000)⟩, ⟨59, true, (370749/1000000)⟩, ⟨49, true, (513499/1000000)⟩, ⟨24, true, (62963/200000)⟩, ⟨123, true, (140383/500000)⟩, ⟨379, true, (68663/500000)⟩, ⟨289, true, (268383/500000)⟩, ⟨56, true, (26977/125000)⟩, ⟨26, true, (25763/200000)⟩, ⟨138, true, (150759/500000)⟩, ⟨368, true, (57759/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨158, false, (404054113267/500000000000)⟩, ⟨489, false, (308988965487/500000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨289, false, (437523/500000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨249, false, (437523/500000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨15, false, (320355194571/500000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨35, false, (430427/500000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56605211707/100000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (626649/1000000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 15, 16, 19, 23, 24, 25, 26, 27, 28, 30, 31, 33, 35, 36, 38, 43, 46, 47, 64, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 107, 108, 109, 110] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 13, [63, 17, 15, 18, 41], ⟨148, true, (74713/250000)⟩⟩, ⟨.polynomial 14, [68, 54, 66, 6, 45], ⟨357, true, (97813/500000)⟩⟩, ⟨.polynomial 16, [16, 55, 5, 9, 39], ⟨17, true, (219593/1000000)⟩⟩, ⟨.polynomial 91, [15, 53, 5, 57, 13], ⟨478, true, (36773/200000)⟩⟩, ⟨.polynomial 83, [11, 58, 29, 59, 12], ⟨179, true, (52589/500000)⟩⟩, ⟨.polynomial 18, [11, 55, 31, 59, 40], ⟨279, true, (4759/25000)⟩⟩, ⟨.polynomial 96, [65, 27, 64, 9, 25, 33, 53], ⟨169, true, (1087/6250)⟩⟩, ⟨.polynomial 63, [12, 35, 10, 18, 21, 68, 54], ⟨126, true, (211281/1000000)⟩⟩]
def state83 : List Endpoint := [⟨126, true, (211281/1000000)⟩, ⟨169, true, (1087/6250)⟩, ⟨279, true, (4759/25000)⟩, ⟨179, true, (52589/500000)⟩, ⟨478, true, (36773/200000)⟩, ⟨17, true, (219593/1000000)⟩, ⟨357, true, (97813/500000)⟩, ⟨148, true, (74713/250000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 92, [31, 67, 70, 22, 74, 32, 39], ⟨26, true, (129087/1000000)⟩⟩, ⟨.polynomial 66, [75, 28, 18, 23, 31, 68, 40], ⟨69, true, (315597/1000000)⟩⟩, ⟨.polynomial 99, [72, 39, 23, 34, 25, 69, 41], ⟨268, true, (2629/20000)⟩⟩, ⟨.polynomial 97, [15, 69, 28, 12, 33, 41, 53], ⟨346, true, (172963/1000000)⟩⟩, ⟨.polynomial 93, [26, 21, 31, 78, 76, 0, 58], ⟨146, true, (243089/1000000)⟩⟩, ⟨.polynomial 73, [12, 71, 42, 22, 73, 6, 44], ⟨689, true, (42411/200000)⟩⟩, ⟨.polynomial 32, [19, 64, 43, 66, 14, 9, 48], ⟨379, true, (27473/200000)⟩⟩, ⟨.polynomial 100, [35, 1, 76, 32, 77, 31, 54], ⟨456, true, (39611/250000)⟩⟩]
def state84 : List Endpoint := [⟨456, true, (39611/250000)⟩, ⟨379, true, (27473/200000)⟩, ⟨689, true, (42411/200000)⟩, ⟨146, true, (243089/1000000)⟩, ⟨346, true, (172963/1000000)⟩, ⟨268, true, (2629/20000)⟩, ⟨69, true, (315597/1000000)⟩, ⟨26, true, (129087/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨456, true, (39611/250000)⟩, ⟨379, true, (27473/200000)⟩, ⟨146, true, (243089/1000000)⟩, ⟨346, true, (172963/1000000)⟩, ⟨268, true, (2629/20000)⟩, ⟨69, true, (315597/1000000)⟩, ⟨26, true, (129087/1000000)⟩, ⟨126, true, (211281/1000000)⟩, ⟨169, true, (1087/6250)⟩, ⟨279, true, (4759/25000)⟩, ⟨179, true, (52589/500000)⟩, ⟨478, true, (36773/200000)⟩, ⟨17, true, (219593/1000000)⟩, ⟨357, true, (97813/500000)⟩, ⟨36, true, (156967/1000000)⟩, ⟨48, true, (36389/100000)⟩, ⟨135, true, (721093/1000000)⟩, ⟨249, true, (728163/1000000)⟩, ⟨137, true, (373361/1000000)⟩, ⟨138, true, (150759/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨478, false, (215989/500000)⟩, ⟨179, false, (121303225827/500000000000)⟩, ⟨459, false, (198565769013/500000000000)⟩, ⟨135, false, (430427/500000)⟩, ⟨349, false, (38602601503/50000000000)⟩, ⟨128, false, (101639459501/125000000000)⟩, ⟨89, false, (174727/200000)⟩, ⟨59, false, (1285815993/2000000000)⟩, ⟨14, false, (744273/1000000)⟩, ⟨39, false, (32231036771/40000000000)⟩, ⟨34, false, (369877743829/500000000000)⟩, ⟨12, false, (433623125349/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 45, 47, 48, 49, 52, 53, 54, 56, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 95, [6, 46, 44], ⟨24, true, (315087/1000000)⟩⟩, ⟨.polynomial 34, [46, 13, 36], ⟨15, true, (405593/1000000)⟩⟩, ⟨.polynomial 78, [46, 45, 2], ⟨245, true, (86111/250000)⟩⟩, ⟨.polynomial 101, [6, 44, 5], ⟨134, true, (127263/250000)⟩⟩, ⟨.polynomial 40, [45, 44, 12], ⟨139, true, (4499/12500)⟩⟩, ⟨.polynomial 87, [42, 41, 15], ⟨149, true, (145589/500000)⟩⟩, ⟨.polynomial 42, [17, 42, 39], ⟨489, true, (73973/200000)⟩⟩, ⟨.polynomial 46, [5], ⟨13, true, (405593/1000000)⟩⟩]
def state85 : List Endpoint := [⟨13, true, (405593/1000000)⟩, ⟨489, true, (73973/200000)⟩, ⟨149, true, (145589/500000)⟩, ⟨139, true, (4499/12500)⟩, ⟨134, true, (127263/250000)⟩, ⟨245, true, (86111/250000)⟩, ⟨15, true, (405593/1000000)⟩, ⟨24, true, (315087/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 47, [4], ⟨145, false, (122737/250000)⟩⟩, ⟨.polynomial 48, [25], ⟨345, false, (278907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 13, 56, 24, 22, 28, 47], ⟨167, true, (31569/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [41, 51, 16, 25, 26, 53, 4], ⟨468, true, (178199/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [38, 46, 16, 19, 29, 6, 5], ⟨469, true, (90401/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [39, 47, 17, 20, 22, 23, 46], ⟨679, true, (13263/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [38, 49, 32, 27, 4, 5], ⟨457, false, (31889/125000)⟩⟩]
def state86 : List Endpoint := [⟨457, false, (31889/125000)⟩, ⟨679, true, (13263/125000)⟩, ⟨469, true, (90401/250000)⟩, ⟨468, true, (178199/1000000)⟩, ⟨167, true, (31569/200000)⟩, ⟨345, false, (278907/1000000)⟩, ⟨145, false, (122737/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-315087/1000000),[])]
def factor4 : Polynomial := [(-1,[1, 5]), (1,[0, 1]), ((433623125349/2000000000000),[])]
def factor5 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-129087/1000000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-405593/1000000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[0]), ((744273/1000000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-405593/1000000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 13]), (1,[0, 4]), (1,[12]), (-1,[0, 12]), ((1285815993/2000000000),[])]
def factor12 : Polynomial := [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12]), ((174727/200000),[])]
def factor13 : Polynomial := [((163889/250000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor14 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-172963/1000000),[])]
def factor18 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3]), ((38602601503/50000000000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-150759/500000),[])]
def factor22 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-4499/12500),[])]
def factor23 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-27473/200000),[])]
def factor25 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), ((-93111/125000),[]), (-1,[3, 8])]
def factor27 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor28 : Polynomial := [(-1,[4, 13]), (1,[3, 4]), (1,[13]), (1,[12]), ((-301434230987/500000000000),[]), (-1,[3, 12])]
def factor29 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-145589/500000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-178199/1000000),[])]
def factor32 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-90401/250000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-36773/200000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((215989/500000),[])]
def factor35 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-73973/200000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-31569/200000),[])]
def factor39 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 13]), (1,[5, 8]), (1,[9, 12]), (-1,[5, 12]), ((121303225827/500000000000),[])]
def factor41 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-13263/125000),[])]
def factor42 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (2,3,4,7) [6] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 3]), (1,[9]), (-1,[1, 9]), (-1,[3, 8]), ((-449/1000),[])]
namespace CoordinateRelation44
def rel : Relation := Relation.quad (3,8,9,1) [6] false
end CoordinateRelation44
def factor44 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation45
def factor45 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation46
def terms : SignedPoly := [(0,[]), (1,[(4,5,9)]), (-1,[(5,9,1)])]
end CoordinateRelation46
def factor46 : Polynomial := [(-1,[3, 4]), (-1,[13]), (1,[]), (1,[3, 12]), (-1,[5, 12]), (1,[4, 5])]
namespace CoordinateRelation47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation47
def factor47 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation48
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation48
def factor48 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation49
def factor49 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
def factor50 : Polynomial := [((-125000/34177),[0]), ((399781/273416),[])]
def factor51 : Polynomial := [((400000/66541),[1]), ((-249908/332705),[])]
def factor52 : Polynomial := [((-125000/34169),[5]), ((435319/136676),[])]
def factor53 : Polynomial := [((200000/50867),[6]), ((-389156/254335),[])]
def factor54 : Polynomial := [((1000000/229653),[9]), ((-624772/229653),[])]
def factor55 : Polynomial := [((200000/60007),[12]), ((-124954/300035),[])]
def factor56 : Polynomial := [((-200000/50867),[6]), ((643491/254335),[])]
def factor57 : Polynomial := [((200000/59153),[8]), ((-315192/295765),[])]
def factor58 : Polynomial := [((-40000/11357),[11]), ((82058/56785),[])]
def factor59 : Polynomial := [((-200000/46841),[4]), ((860854/234205),[])]
def factor60 : Polynomial := [((200000/46841),[2]), ((-626649/234205),[])]
def factor61 : Polynomial := [((200000/46841),[4]), ((-626649/234205),[])]
def factor62 : Polynomial := [((-200000/59153),[8]), ((610957/295765),[])]
def factor63 : Polynomial := [((-1000000/157181),[13]), ((1000000/157181),[])]
def factor64 : Polynomial := [((-500000/152321),[3]), ((397354/152321),[])]
def factor65 : Polynomial := [((-400000/66541),[1]), ((582613/332705),[])]
def factor66 : Polynomial := [((125000/34177),[0]), ((-126365/273416),[])]
def factor67 : Polynomial := [((1000000/157181),[13]), ((-842819/157181),[])]
def factor68 : Polynomial := [((-1000000/161463),[10]), ((1000000/161463),[])]
def factor69 : Polynomial := [((500000/152321),[3]), ((-245033/152321),[])]
def factor70 : Polynomial := [((-200000/60007),[12]), ((424989/300035),[])]
def factor71 : Polynomial := [((-2000000/310799),[7]), ((749529/310799),[])]
def factor72 : Polynomial := [((1000000/161463),[10]), ((-838537/161463),[])]
def factor73 : Polynomial := [((-200000/46841),[2]), ((860854/234205),[])]
def factor74 : Polynomial := [((-1000000/229653),[9]), ((854425/229653),[])]
def factor75 : Polynomial := [((125000/34169),[5]), ((-298643/136676),[])]
def factor76 : Polynomial := [((40000/11357),[11]), ((-25273/56785),[])]
def factor77 : Polynomial := [((2000000/310799),[7]), ((-438730/310799),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72, factor73, factor74, factor75, factor76, factor77]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72, .physical 73, .physical 74, .physical 75, .physical 76, .physical 77], [(34,[0]), (44,[0, 50]), (12,[0, 51]), (2,[0, 52]), (7,[0, 53]), (10,[0, 54]), (5,[0, 55]), (20,[1, 56]), (1,[1, 57]), (2,[1, 58]), (24,[2, 59]), (62,[3, 60]), (29,[3, 61]), (53,[3, 53]), (7,[3, 62]), (3,[4, 63]), (5,[5, 64]), (42,[6, 65]), (85,[6, 59]), (110,[6, 57]), (1,[7, 63]), (266,[8]), (1,[8, 66]), (35,[8, 65]), (39,[8, 60]), (50,[8, 61]), (113,[8, 62]), (11,[8, 58]), (23,[8, 55]), (13,[8, 67]), (4,[9, 68]), (491,[10]), (22,[10, 66]), (4,[10, 65]), (85,[10, 60]), (49,[10, 69]), (97,[10, 56]), (49,[10, 58]), (3,[10, 70]), (1,[10, 67]), (7,[11, 71]), (6,[12, 71]), (118,[13, 71]), (958,[14]), (5,[14, 50]), (36,[14, 61]), (2,[14, 72]), (91,[14, 70]), (310,[15]), (360,[15, 69]), (118,[15, 52]), (4,[15, 72]), (5,[15, 58]), (17,[15, 70]), (11,[15, 67]), (42,[16, 51]), (90,[17, 63]), (11,[18]), (2,[18, 51]), (59,[18, 60]), (7,[18, 59]), (9,[18, 52]), (51,[18, 53]), (91,[18, 62]), (128,[18, 55]), (12,[18, 67]), (103,[19, 71]), (1000,[20]), (12,[20, 69]), (36,[20, 61]), (72,[20, 70]), (47,[20, 67]), (3,[21, 50]), (59,[21, 73]), (51,[21, 56]), (2,[21, 71]), (94,[21, 57]), (1,[21, 74]), (77,[21, 70]), (23,[22, 71]), (570,[23]), (23,[23, 50]), (229,[23, 69]), (65,[23, 75]), (20,[23, 58]), (2,[24, 76]), (28,[25, 51]), (4,[25, 71]), (36,[26, 68]), (28,[27, 54]), (3,[28, 63]), (143,[29]), (19,[29, 50]), (67,[29, 61]), (118,[29, 72]), (43,[29, 70]), (13,[29, 67]), (82,[30, 73]), (15,[30, 57]), (15,[31, 63]), (30,[32, 68]), (14,[33, 66]), (27,[33, 63]), (8,[34, 71]), (727,[35]), (97,[35, 53]), (8,[35, 77]), (132,[35, 72]), (53,[35, 58]), (3,[35, 67]), (62,[36, 55]), (703,[37]), (2,[37, 50]), (4,[37, 65]), (85,[37, 60]), (97,[37, 56]), (75,[37, 72]), (2,[37, 58]), (12,[37, 67]), (49,[38, 68]), (112,[39]), (11,[39, 50]), (12,[39, 69]), (6,[39, 59]), (113,[39, 57]), (114,[39, 70]), (4,[39, 67]), (103,[40, 68]), (13,[41, 68]), (645,[42]), (2,[42, 50]), (57,[42, 64]), (2,[42, 75]), (97,[42, 53]), (8,[42, 77]), (4,[42, 67]), (12,[43, 63]), (9,[44, 71]), (14,[45, 73]), (5,[45, 70]), (6,[46, 51]), (1,[46, 74]), (11,[46, 70]), (63,[47, 71]), (7,[47, 57]), (11,[47, 70]), (2,[48, 75]), (43,[48, 56]), (2,[48, 77]), (1,[48, 74]), (3,[48, 58]), (369,[49]), (59,[49, 73]), (2,[49, 52]), (8,[49, 56]), (62,[49, 77]), (85,[49, 57]), (40,[49, 72]), (11,[49, 70]), (3,[49, 67]), (2,[66, 66, 62]), (1,[66, 60, 71]), (1,[66, 73, 63]), (4,[66, 69, 62]), (1,[66, 69, 68]), (1,[50, 59, 74]), (1,[66, 52, 53]), (1,[66, 52, 62]), (1,[50, 75, 68]), (3,[66, 62, 58]), (1,[50, 54, 68]), (1,[51, 59, 75]), (1,[51, 59, 71]), (1,[51, 59, 76]), (2,[51, 71, 55]), (3,[73, 69, 59]), (1,[73, 59, 52]), (1,[73, 59, 71]), (1,[60, 59, 63]), (1,[73, 52, 76]), (3,[73, 71, 55]), (3,[73, 76, 55]), (1,[64, 71, 70]), (3,[69, 62, 55]), (1,[69, 74, 68]), (4,[69, 74, 55]), (2,[59, 52, 68]), (1,[59, 52, 63]), (1,[59, 71, 70]), (2,[59, 54, 68]), (1,[61, 74, 63]), (1,[52, 56, 68]), (1,[52, 53, 55]), (1,[52, 55, 55]), (1,[56, 72, 63]), (1,[71, 68, 70]), (2,[57, 68, 63]), (3,[54, 68, 55]), (1,[74, 68, 63]), (4,[74, 58, 55]), (2,[68, 55, 63]), (5,[58, 55, 55])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t5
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
  · have he := hb (⟨24, true, (315087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((315087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, false, (433623125349/2000000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,1)) ≤ (((433623125349/2000000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (129087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((129087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (405593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((405593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, false, (744273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((744273/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (405593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((405593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, false, (1285815993/2000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,5,9)) ≤ (((1285815993/2000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, false, (174727/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,8,9)) ≤ (((174727/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (86111/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((86111/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (172963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((172963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, false, (38602601503/50000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,9)) ≤ (((38602601503/50000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (150759/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((150759/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (4499/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((4499/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (27473/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((27473/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, false, (31889/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,7)) ≤ (((31889/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, false, (198565769013/500000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((198565769013/500000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (145589/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((145589/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (178199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((178199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (90401/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((90401/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (36773/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((36773/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (215989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((215989/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (73973/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((73973/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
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
  · have he := hb (⟨167, true, (31569/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((31569/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, false, (121303225827/500000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (1,7,9)) ≤ (((121303225827/500000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (13263/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((13263/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation44.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation44.rel.index facts true).getD [] = (CoordinateRelation44.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.rel.terms) hs (by decide +kernel) hr
    unfold factor44
    norm_num [CoordinateRelation44.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation46.terms (by
      have hcap := p.radial_depth.2
      have hside := (p.square 3).2.2.2
      norm_num [CoordinateRelation46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation47.terms (by simpa [CoordinateRelation47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation47.terms) hs (by decide +kernel) hr
    unfold factor47
    norm_num [CoordinateRelation47.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation48.terms (by simpa [CoordinateRelation48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation49.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation49.terms) hs (by decide +kernel) hr
    unfold factor49
    norm_num [CoordinateRelation49.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (399781/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (62477/500000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (435319/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (97289/250000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (156193/250000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (62477/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (643491/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (39399/125000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (41029/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor58
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (430427/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor59
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (626649/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor60
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (626649/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor61
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (610957/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor62
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor63
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (198677/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor64
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (582613/2000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor65
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (25273/200000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor66
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (842819/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor67
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor68
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (245033/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor69
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (424989/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor70
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (749529/2000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor71
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (838537/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor72
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (430427/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor73
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (34177/40000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor74
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (298643/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor75
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (25273/200000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor76
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43873/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor77
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact weighted_false p hbox hs hstate86


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(582613/2000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨7,(749529/2000000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmll
