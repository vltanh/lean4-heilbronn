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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmmmpmh

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmpmhh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpmhh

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

def splitBox : Box := [((31/251),(552799/1000000)), ((31/251),(485431/1000000)), ((122193/200000),(220/251)), ((331582803/502000000),(220/251)), ((122193/200000),(220/251)), ((447201/1000000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((274013/500000),(841123/1000000)), ((818457/1000000),1), ((31/251),(343169/1000000)), ((31/251),(31039/62500)), ((378199/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-68051623205529/251000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((121319994651/15687500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-9962714223/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((41792040597/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((68793109/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1542264419519/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-59027162794471/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11817269152301/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-101542014999/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1236066369651/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-219010132989/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4003346918129/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((15778101505799/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((55058868553021/100400000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((13974021919408271/25200400000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨478, false, (94874031/251000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨459, false, (35999784557/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨125, false, (52177138611/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (19057726485243/31375000000000)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (21431748146133/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (2711663491798433/7875125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (7178291707/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (21737733581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21737733581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52701329019/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52701329019/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42992586083/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42992586083/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (94874031/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((94874031/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (66334054667/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((66334054667/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (35999784557/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((35999784557/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (42415627713107/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((42415627713107/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (27642685253867/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((27642685253867/50200000000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,1,8) false (51070197989/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51070197989/63001000000))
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
    cap_seed hs (2,5,8) false (10285416267/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10285416267/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52177138611/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52177138611/63001000000))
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
    cap_seed hs (2,4,5) true (13974021919408271/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((13974021919408271/25200400000000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (19057726485243/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((19057726485243/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (55058868553021/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((55058868553021/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (3266514459/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((3266514459/3937562500))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (21431748146133/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-21431748146133/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,8) true (139870906188757/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-139870906188757/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (2711663491798433/7875125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-2711663491798433/7875125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (57984372286893/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-57984372286893/100400000000000))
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (59027162794471/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-59027162794471/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (59667945333/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-59667945333/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (7178291707/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-7178291707/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(-1,[134, 168]), (-1,[136, 148]), (1,[138, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 8 4 5 1 7
def clause : Clause := [[(1,[145, 378]), (-1,[157, 348]), (-1,[147, 358]), (-1,[457, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 83, 67], ⟨25, true, (299939/1000000)⟩⟩, ⟨.polynomial 1, [68, 65, 40], ⟨125, true, (421167/1000000)⟩⟩, ⟨.polynomial 2, [9, 49, 46], ⟨157, false, (236467/1000000)⟩⟩, ⟨.polynomial 3, [96, 88, 94, 92, 31], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [97, 86, 3, 92, 31], ⟨28, true, (105461/1000000)⟩⟩, ⟨.polynomial 5, [94, 83, 93, 89, 28], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [88, 85, 87, 86, 27], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [99, 75, 6, 78, 26], ⟨26, true, (12137/125000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (12137/125000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (105461/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨125, true, (421167/1000000)⟩, ⟨25, true, (299939/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 76, 79, 6, 27], ⟨126, true, (18757/125000)⟩⟩, ⟨.polynomial 9, [102, 64, 98, 83, 29], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [70, 62, 68, 66, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [70, 52, 68, 55, 16], ⟨347, true, (162851/1000000)⟩⟩, ⟨.polynomial 12, [101, 79, 95, 89, 40], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [96, 79, 95, 80, 41], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [7, 47, 96, 51, 16], ⟨59, true, (27897/250000)⟩⟩, ⟨.polynomial 15, [11, 52, 94, 71, 23], ⟨15, true, (21567/200000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (21567/200000)⟩, ⟨59, true, (27897/250000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (162851/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (18757/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [96, 58, 95, 59, 16], ⟨14, true, (150367/1000000)⟩⟩, ⟨.polynomial 17, [76, 56, 73, 61, 24], ⟨137, true, (27991/100000)⟩⟩, ⟨.polynomial 18, [77, 50, 71, 61, 27], ⟨146, true, (144597/1000000)⟩⟩, ⟨.polynomial 19, [89, 49, 80, 60, 23], ⟨279, true, (137291/1000000)⟩⟩, ⟨.polynomial 20, [55, 10, 69, 102, 74, 98, 41], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 21, [53, 20, 99, 19, 101, 89, 36], ⟨16, true, (56971/500000)⟩⟩, ⟨.polynomial 22, [75, 89, 72, 20, 4, 90, 42], ⟨167, true, (49037/500000)⟩⟩, ⟨.polynomial 23, [76, 88, 72, 21, 74, 91, 43], ⟨169, true, (60467/500000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (60467/500000)⟩, ⟨167, true, (49037/500000)⟩, ⟨16, true, (56971/500000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨279, true, (137291/1000000)⟩, ⟨146, true, (144597/1000000)⟩, ⟨137, true, (27991/100000)⟩, ⟨14, true, (150367/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 97, 64, 91, 65, 90, 38], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 25, [109, 76, 60, 21, 10, 78, 35], ⟨69, true, (134413/1000000)⟩⟩, ⟨.polynomial 26, [65, 84, 70, 15, 73, 78, 33], ⟨378, true, (53377/500000)⟩⟩, ⟨.polynomial 27, [26, 71, 94, 10, 110, 99, 34], ⟨27, true, (203373/1000000)⟩⟩, ⟨.polynomial 28, [112, 72, 64, 11, 111, 9, 35], ⟨67, true, (2527/20000)⟩⟩, ⟨.polynomial 29, [13, 4, 109, 76, 111, 73, 31], ⟨47, true, (121499/1000000)⟩⟩, ⟨.polynomial 30, [19, 1, 112, 80, 20, 66, 57], ⟨678, true, (12529/125000)⟩⟩, ⟨.polynomial 31, [91, 8, 79, 81, 90, 67, 41], ⟨467, true, (104701/1000000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (104701/1000000)⟩, ⟨678, true, (12529/125000)⟩, ⟨47, true, (121499/1000000)⟩, ⟨67, true, (2527/20000)⟩, ⟨27, true, (203373/1000000)⟩, ⟨378, true, (53377/500000)⟩, ⟨69, true, (134413/1000000)⟩, ⟨478, true, (6461/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 81, 84, 67, 21, 8, 42], ⟨689, true, (37423/250000)⟩⟩, ⟨.polynomial 33, [89, 63, 85, 67, 22, 64, 35], ⟨379, true, (12073/100000)⟩⟩, ⟨.polynomial 34, [6, 117, 101], ⟨25, true, (389373/1000000)⟩⟩, ⟨.polynomial 35, [5, 118, 82], ⟨45, true, (307499/1000000)⟩⟩, ⟨.polynomial 36, [119, 7, 72], ⟨56, true, (6247/20000)⟩⟩, ⟨.polynomial 37, [15, 115, 69], ⟨18, true, (149971/500000)⟩⟩, ⟨.polynomial 38, [9, 116, 7], ⟨78, true, (159791/500000)⟩⟩, ⟨.polynomial 39, [115, 107, 18], ⟨235, true, (320179/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨78, true, (159791/500000)⟩, ⟨18, true, (149971/500000)⟩, ⟨56, true, (6247/20000)⟩, ⟨45, true, (307499/1000000)⟩, ⟨25, true, (389373/1000000)⟩, ⟨379, true, (12073/100000)⟩, ⟨689, true, (37423/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨78, true, (159791/500000)⟩, ⟨18, true, (149971/500000)⟩, ⟨56, true, (6247/20000)⟩, ⟨45, true, (307499/1000000)⟩, ⟨25, true, (389373/1000000)⟩, ⟨379, true, (12073/100000)⟩, ⟨689, true, (37423/250000)⟩, ⟨467, true, (104701/1000000)⟩, ⟨47, true, (121499/1000000)⟩, ⟨67, true, (2527/20000)⟩, ⟨27, true, (203373/1000000)⟩, ⟨378, true, (53377/500000)⟩, ⟨69, true, (134413/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (60467/500000)⟩, ⟨167, true, (49037/500000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨279, true, (137291/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (162851/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (18757/125000)⟩, ⟨26, true, (12137/125000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (105461/1000000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨459, false, (35999784557/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨125, false, (52177138611/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (19057726485243/31375000000000)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 96, 98, 99, 100, 102, 103, 104, 107, 108, 109, 111, 112, 114, 115, 118, 119, 122, 123, 126, 127, 129, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 80, 8], ⟨247, true, (290701/1000000)⟩⟩, ⟨.polynomial 41, [83, 19, 60], ⟨259, true, (323291/1000000)⟩⟩, ⟨.polynomial 42, [24, 8, 66], ⟨349, true, (376581/1000000)⟩⟩, ⟨.polynomial 43, [24, 9, 62], ⟨359, true, (344873/1000000)⟩⟩, ⟨.polynomial 44, [78, 76, 19], ⟨139, true, (153467/500000)⟩⟩, ⟨.polynomial 45, [19, 69, 62], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 46, [69, 67, 22], ⟨156, true, (142037/500000)⟩⟩, ⟨.polynomial 47, [27, 66, 64], ⟨589, true, (317143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (317143/1000000)⟩, ⟨156, true, (142037/500000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (153467/500000)⟩, ⟨359, true, (344873/1000000)⟩, ⟨349, true, (376581/1000000)⟩, ⟨259, true, (323291/1000000)⟩, ⟨247, true, (290701/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [68, 59], ⟨59, true, (5667/50000)⟩⟩, ⟨.polynomial 49, [9, 56], ⟨234, true, (73313/500000)⟩⟩, ⟨.polynomial 50, [3, 46], ⟨146, true, (4169/25000)⟩⟩, ⟨.polynomial 51, [82], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 52, [87], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [69, 98, 107, 39, 68, 65], ⟨56, false, (288537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [69, 96, 106, 25, 111, 68], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [70, 97, 107, 26, 43, 65], ⟨78, false, (78251/125000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (78251/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (288537/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (4169/25000)⟩, ⟨234, true, (73313/500000)⟩, ⟨59, true, (5667/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 98, 108, 27, 111, 16], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 34, 20, 44, 107, 12, 79], ⟨169, true, (84619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 90, 31, 45, 111, 94, 12], ⟨468, true, (13829/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [72, 91, 32, 46, 110, 42, 11], ⟨568, true, (407/2000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 92, 33, 47, 21, 32, 77], ⟨678, true, (120629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 91, 113, 30, 111, 86, 83], ⟨179, true, (62271/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [8, 83, 32, 114, 115, 91, 3], ⟨478, true, (65137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [9, 84, 33, 115, 114, 3], ⟨578, true, (144639/1000000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (144639/1000000)⟩, ⟨478, true, (65137/500000)⟩, ⟨179, true, (62271/500000)⟩, ⟨678, true, (120629/1000000)⟩, ⟨568, true, (407/2000)⟩, ⟨468, true, (13829/100000)⟩, ⟨169, true, (84619/500000)⟩, ⟨357, true, (136693/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [74, 4, 113, 27, 43, 26], ⟨16, true, (11833/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [74, 83, 114, 0, 29, 96, 94], ⟨456, true, (2226/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 5, 115, 36, 123, 114, 113], ⟨236, true, (15079/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [74, 1, 110, 112, 82, 79], ⟨56, false, (550529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 2, 111, 113, 112, 26], ⟨269, true, (170613/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [76, 3, 112, 114, 74, 97], ⟨469, false, (566897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [77, 4, 113, 115, 74, 66], ⟨156, false, (497/800)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [78, 5, 114, 116, 73, 66], ⟨569, false, (548333/1000000)⟩⟩]
def state8 : List Endpoint := [⟨569, false, (548333/1000000)⟩, ⟨156, false, (497/800)⟩, ⟨469, false, (566897/1000000)⟩, ⟨269, true, (170613/1000000)⟩, ⟨56, false, (550529/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨456, true, (2226/15625)⟩, ⟨16, true, (11833/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, false, (548333/1000000)⟩, ⟨156, false, (497/800)⟩, ⟨469, false, (566897/1000000)⟩, ⟨269, true, (170613/1000000)⟩, ⟨56, false, (550529/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨456, true, (2226/15625)⟩, ⟨578, true, (144639/1000000)⟩, ⟨478, true, (65137/500000)⟩, ⟨179, true, (62271/500000)⟩, ⟨568, true, (407/2000)⟩, ⟨169, true, (84619/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (78251/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (4169/25000)⟩, ⟨234, true, (73313/500000)⟩, ⟨59, true, (5667/50000)⟩, ⟨156, true, (142037/500000)⟩, ⟨489, true, (9043/31250)⟩, ⟨359, true, (344873/1000000)⟩, ⟨349, true, (376581/1000000)⟩, ⟨247, true, (290701/1000000)⟩, ⟨18, true, (149971/500000)⟩, ⟨56, true, (6247/20000)⟩, ⟨25, true, (389373/1000000)⟩, ⟨379, true, (12073/100000)⟩, ⟨689, true, (37423/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (18757/125000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 34, 35, 37, 38, 39, 55, 56, 57, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 17, 32, 82, 84, 73, 70], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [45, 57, 77, 33, 25, 65, 9], ⟨467, true, (122581/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [46, 58, 78, 34, 83, 64, 23], ⟨469, true, (82133/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 32, 6, 79, 94, 28, 89], ⟨16, true, (66641/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [45, 60, 3, 75, 32, 13, 59], ⟨679, true, (5207/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [45, 16, 74, 76, 79, 28], ⟨346, true, (64299/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [46, 17, 75, 77, 78, 28], ⟨356, true, (70011/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [47, 18, 76, 78, 80, 70, 28], ⟨468, true, (144487/1000000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (144487/1000000)⟩, ⟨356, true, (70011/500000)⟩, ⟨346, true, (64299/500000)⟩, ⟨679, true, (5207/50000)⟩, ⟨16, true, (66641/500000)⟩, ⟨469, true, (82133/250000)⟩, ⟨467, true, (122581/1000000)⟩, ⟨368, true, (22547/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 68, 72, 75, 98, 34, 4], ⟨67, true, (75077/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 69, 73, 76, 98, 96, 34], ⟨78, true, (187483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [49, 70, 74, 77, 83, 40, 80], ⟨378, true, (4323/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 71, 75, 78, 3, 21, 67], ⟨678, true, (128659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [50, 21, 73, 76, 28, 52], ⟨137, false, (588157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [15, 8, 74, 11, 94, 16], ⟨279, true, (77739/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 69, 75, 22, 31, 70, 25], ⟨167, true, (58803/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [16, 0, 73, 75, 90, 89, 9], ⟨347, true, (38447/200000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (38447/200000)⟩, ⟨167, true, (58803/500000)⟩, ⟨279, true, (77739/500000)⟩, ⟨137, false, (588157/1000000)⟩, ⟨678, true, (128659/1000000)⟩, ⟨378, true, (4323/31250)⟩, ⟨78, true, (187483/500000)⟩, ⟨67, true, (75077/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [16, 11, 73, 74, 82, 8, 37], ⟨478, true, (67519/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 72, 74, 24, 10, 16, 86], ⟨367, true, (25499/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 73, 75, 25, 38, 74, 29], ⟨167, true, (13473/100000)⟩⟩, ⟨.polynomial 53, [1, 77], ⟨35, true, (350923/500000)⟩⟩, ⟨.polynomial 54, [78, 8], ⟨58, true, (728509/1000000)⟩⟩, ⟨.polynomial 55, [98, 16], ⟨249, true, (70399/100000)⟩⟩, ⟨.polynomial 56, [4, 80], ⟨135, true, (350923/500000)⟩⟩, ⟨.polynomial 57, [113, 108, 15], ⟨48, true, (330487/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (330487/1000000)⟩, ⟨135, true, (350923/500000)⟩, ⟨249, true, (70399/100000)⟩, ⟨58, true, (728509/1000000)⟩, ⟨35, true, (350923/500000)⟩, ⟨167, true, (13473/100000)⟩, ⟨367, true, (25499/250000)⟩, ⟨478, true, (67519/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [112, 15, 82], ⟨56, true, (168077/500000)⟩⟩, ⟨.polynomial 59, [75, 0, 110], ⟨568, false, (447341/1000000)⟩⟩, ⟨.polynomial 60, [22, 111, 82], ⟨18, true, (159641/500000)⟩⟩, ⟨.polynomial 61, [32, 107, 20], ⟨235, true, (176827/500000)⟩⟩, ⟨.polynomial 62, [33, 105, 10], ⟨237, true, (78907/250000)⟩⟩, ⟨.polynomial 63, [111, 109, 35], ⟨245, true, (20529/62500)⟩⟩, ⟨.polynomial 64, [109, 16, 87], ⟨259, true, (170739/500000)⟩⟩, ⟨.polynomial 65, [15, 59, 92], ⟨349, true, (81193/200000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (81193/200000)⟩, ⟨259, true, (170739/500000)⟩, ⟨245, true, (20529/62500)⟩, ⟨237, true, (78907/250000)⟩, ⟨235, true, (176827/500000)⟩, ⟨18, true, (159641/500000)⟩, ⟨568, false, (447341/1000000)⟩, ⟨56, true, (168077/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨349, true, (81193/200000)⟩, ⟨259, true, (170739/500000)⟩, ⟨245, true, (20529/62500)⟩, ⟨237, true, (78907/250000)⟩, ⟨235, true, (176827/500000)⟩, ⟨18, true, (159641/500000)⟩, ⟨568, false, (447341/1000000)⟩, ⟨56, true, (168077/500000)⟩, ⟨48, true, (330487/1000000)⟩, ⟨135, true, (350923/500000)⟩, ⟨249, true, (70399/100000)⟩, ⟨58, true, (728509/1000000)⟩, ⟨35, true, (350923/500000)⟩, ⟨167, true, (13473/100000)⟩, ⟨367, true, (25499/250000)⟩, ⟨478, true, (67519/500000)⟩, ⟨137, false, (588157/1000000)⟩, ⟨378, true, (4323/31250)⟩, ⟨78, true, (187483/500000)⟩, ⟨679, true, (5207/50000)⟩, ⟨469, true, (82133/250000)⟩, ⟨368, true, (22547/200000)⟩, ⟨156, false, (497/800)⟩, ⟨469, false, (566897/1000000)⟩, ⟨56, false, (550529/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨179, true, (62271/500000)⟩, ⟨568, true, (407/2000)⟩, ⟨169, true, (84619/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (78251/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (4169/25000)⟩, ⟨234, true, (73313/500000)⟩, ⟨59, true, (5667/50000)⟩, ⟨25, true, (389373/1000000)⟩, ⟨379, true, (12073/100000)⟩, ⟨38, true, (243/2500)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 27, 29, 31, 33, 34, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 59, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [29, 38, 64], ⟨359, true, (350423/1000000)⟩⟩, ⟨.polynomial 67, [77, 22, 64], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 68, [78, 77, 30], ⟨139, true, (177619/500000)⟩⟩, ⟨.polynomial 69, [73, 71, 29], ⟨149, true, (155271/500000)⟩⟩, ⟨.polynomial 70, [19, 72, 66], ⟨489, true, (160519/500000)⟩⟩, ⟨.polynomial 71, [72, 70, 18], ⟨156, true, (32073/100000)⟩⟩, ⟨.polynomial 72, [71, 70, 25], ⟨569, true, (14507/50000)⟩⟩, ⟨.polynomial 4, [99, 18, 44, 46, 67], ⟨28, true, (60239/500000)⟩⟩]
def state13 : List Endpoint := [⟨28, true, (60239/500000)⟩, ⟨569, true, (14507/50000)⟩, ⟨156, true, (32073/100000)⟩, ⟨489, true, (160519/500000)⟩, ⟨149, true, (155271/500000)⟩, ⟨139, true, (177619/500000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350423/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [19, 96, 44, 13, 63], ⟨15, true, (14823/125000)⟩⟩, ⟨.polynomial 73, [93, 10, 19, 92, 63], ⟨269, true, (175339/1000000)⟩⟩, ⟨.polynomial 10, [89, 8, 87, 19, 43], ⟨358, true, (70851/500000)⟩⟩, ⟨.polynomial 74, [88, 8, 11, 9, 44], ⟨389, true, (107013/500000)⟩⟩, ⟨.polynomial 75, [21, 26, 41, 88, 28], ⟨356, true, (5733/40000)⟩⟩, ⟨.polynomial 76, [48, 85, 15, 90, 45], ⟨248, true, (14439/100000)⟩⟩, ⟨.polynomial 12, [26, 96, 103, 18, 75], ⟨357, true, (142263/1000000)⟩⟩, ⟨.polynomial 77, [6, 0, 104, 24, 75], ⟨157, true, (23429/250000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (23429/250000)⟩, ⟨357, true, (142263/1000000)⟩, ⟨248, true, (14439/100000)⟩, ⟨356, true, (5733/40000)⟩, ⟨389, true, (107013/500000)⟩, ⟨358, true, (70851/500000)⟩, ⟨269, true, (175339/1000000)⟩, ⟨15, true, (14823/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [28, 81, 105, 3, 40], ⟨357, true, (142773/1000000)⟩⟩, ⟨.polynomial 79, [106, 44, 28, 82, 41], ⟨578, true, (78721/500000)⟩⟩, ⟨.polynomial 80, [27, 90, 7, 92, 61], ⟨345, true, (125289/1000000)⟩⟩, ⟨.polynomial 16, [24, 15, 107, 88, 60], ⟨14, true, (29/160)⟩⟩, ⟨.polynomial 81, [27, 41, 107, 7, 26], ⟨36, true, (114511/1000000)⟩⟩, ⟨.polynomial 82, [28, 84, 108, 15, 27], ⟨16, true, (68281/500000)⟩⟩, ⟨.polynomial 83, [14, 11, 33, 108, 74], ⟨38, true, (103913/1000000)⟩⟩, ⟨.polynomial 84, [33, 42, 13, 91, 46], ⟨279, true, (19761/125000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (19761/125000)⟩, ⟨38, true, (103913/1000000)⟩, ⟨16, true, (68281/500000)⟩, ⟨36, true, (114511/1000000)⟩, ⟨14, true, (29/160)⟩, ⟨345, true, (125289/1000000)⟩, ⟨578, true, (78721/500000)⟩, ⟨357, true, (142773/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [90, 3, 21, 31, 23, 2, 73], ⟨69, true, (202989/1000000)⟩⟩, ⟨.polynomial 86, [90, 2, 39, 36, 8, 112, 55], ⟨356, true, (9709/62500)⟩⟩, ⟨.polynomial 87, [12, 101, 21, 51, 36, 47, 76], ⟨346, true, (37513/250000)⟩⟩, ⟨.polynomial 88, [34, 44, 114, 10, 38, 41, 58], ⟨568, true, (213617/1000000)⟩⟩, ⟨.polynomial 27, [65, 98, 110, 8, 117, 113, 74], ⟨27, true, (229859/1000000)⟩⟩, ⟨.polynomial 28, [36, 99, 94, 9, 118, 63, 75], ⟨67, true, (150609/1000000)⟩⟩, ⟨.polynomial 29, [21, 45, 35, 103, 41, 100, 73], ⟨47, true, (135631/1000000)⟩⟩, ⟨.polynomial 89, [123, 3, 35, 118, 68, 52, 91], ⟨268, true, (110271/1000000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (110271/1000000)⟩, ⟨47, true, (135631/1000000)⟩, ⟨67, true, (150609/1000000)⟩, ⟨27, true, (229859/1000000)⟩, ⟨568, true, (213617/1000000)⟩, ⟨346, true, (37513/250000)⟩, ⟨356, true, (9709/62500)⟩, ⟨69, true, (202989/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨268, true, (110271/1000000)⟩, ⟨47, true, (135631/1000000)⟩, ⟨67, true, (150609/1000000)⟩, ⟨27, true, (229859/1000000)⟩, ⟨346, true, (37513/250000)⟩, ⟨356, true, (9709/62500)⟩, ⟨69, true, (202989/1000000)⟩, ⟨279, true, (19761/125000)⟩, ⟨38, true, (103913/1000000)⟩, ⟨16, true, (68281/500000)⟩, ⟨36, true, (114511/1000000)⟩, ⟨14, true, (29/160)⟩, ⟨345, true, (125289/1000000)⟩, ⟨578, true, (78721/500000)⟩, ⟨157, true, (23429/250000)⟩, ⟨389, true, (107013/500000)⟩, ⟨358, true, (70851/500000)⟩, ⟨15, true, (14823/125000)⟩, ⟨569, true, (14507/50000)⟩, ⟨489, true, (160519/500000)⟩, ⟨149, true, (155271/500000)⟩, ⟨139, true, (177619/500000)⟩, ⟨138, true, (59747/200000)⟩, ⟨245, true, (20529/62500)⟩, ⟨237, true, (78907/250000)⟩, ⟨18, true, (159641/500000)⟩, ⟨48, true, (330487/1000000)⟩, ⟨135, true, (350923/500000)⟩, ⟨249, true, (70399/100000)⟩, ⟨58, true, (728509/1000000)⟩, ⟨35, true, (350923/500000)⟩, ⟨167, true, (13473/100000)⟩, ⟨367, true, (25499/250000)⟩, ⟨378, true, (4323/31250)⟩, ⟨78, true, (187483/500000)⟩, ⟨469, true, (82133/250000)⟩, ⟨156, false, (497/800)⟩, ⟨56, false, (550529/1000000)⟩, ⟨236, true, (15079/125000)⟩, ⟨179, true, (62271/500000)⟩, ⟨169, true, (84619/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 23, 25, 27, 28, 29, 30, 34, 35, 37, 40, 41, 42, 43, 44, 45, 46, 49, 50, 52, 54, 56, 57, 58, 60, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [70, 75, 22, 35, 77, 40, 42], ⟨689, true, (193891/1000000)⟩⟩, ⟨.polynomial 91, [18, 65, 26, 67, 30, 40, 47], ⟨79, true, (157141/1000000)⟩⟩, ⟨.polynomial 33, [29, 66, 24, 68, 18, 41, 48], ⟨379, true, (8271/62500)⟩⟩, ⟨.polynomial 34, [6, 91, 84], ⟨25, true, (415859/1000000)⟩⟩, ⟨.polynomial 92, [14, 6, 36], ⟨37, true, (91779/250000)⟩⟩, ⟨.polynomial 35, [6, 93, 79], ⟨45, true, (321631/1000000)⟩⟩, ⟨.polynomial 93, [7, 4, 75], ⟨49, true, (96443/250000)⟩⟩, ⟨.polynomial 36, [95, 9, 74], ⟨56, true, (336609/1000000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (336609/1000000)⟩, ⟨49, true, (96443/250000)⟩, ⟨45, true, (321631/1000000)⟩, ⟨37, true, (91779/250000)⟩, ⟨25, true, (415859/1000000)⟩, ⟨379, true, (8271/62500)⟩, ⟨79, true, (157141/1000000)⟩, ⟨689, true, (193891/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 37, [17, 94, 73], ⟨18, true, (161281/500000)⟩⟩, ⟨.polynomial 39, [47, 91, 14], ⟨235, true, (23061/62500)⟩⟩, ⟨.polynomial 94, [91, 90, 24], ⟨125, true, (421883/1000000)⟩⟩, ⟨.polynomial 41, [92, 18, 77], ⟨259, true, (43011/125000)⟩⟩, ⟨.polynomial 95, [86, 83, 26], ⟨145, true, (69929/250000)⟩⟩, ⟨.polynomial 46, [27, 80, 44], ⟨156, true, (160723/500000)⟩⟩, ⟨.polynomial 47, [27, 80, 78], ⟨589, true, (171721/500000)⟩⟩, ⟨.polynomial 48, [33, 52], ⟨59, true, (67/500)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (67/500)⟩, ⟨589, true, (171721/500000)⟩, ⟨156, true, (160723/500000)⟩, ⟨145, true, (69929/250000)⟩, ⟨259, true, (43011/125000)⟩, ⟨125, true, (421883/1000000)⟩, ⟨235, true, (23061/62500)⟩, ⟨18, true, (161281/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [6, 72], ⟨234, true, (168973/1000000)⟩⟩, ⟨.polynomial 50, [3, 66], ⟨146, true, (188699/1000000)⟩⟩, ⟨.polynomial 51, [5], ⟨134, false, (180071/250000)⟩⟩, ⟨.polynomial 52, [31], ⟨135, false, (874711/1000000)⟩⟩, ⟨.polynomial 52, [47], ⟨345, false, (149077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 102, 109, 24, 51, 11], ⟨357, true, (18041/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 27, 14, 32, 109, 43, 90], ⟨169, true, (193709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [85, 1, 111, 18, 40, 50], ⟨157, true, (18799/200000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (18799/200000)⟩, ⟨169, true, (193709/1000000)⟩, ⟨357, true, (18041/125000)⟩, ⟨345, false, (149077/500000)⟩, ⟨135, false, (874711/1000000)⟩, ⟨134, false, (180071/250000)⟩, ⟨146, true, (188699/1000000)⟩, ⟨234, true, (168973/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 56, 26, 34, 53, 40, 37], ⟨568, true, (119963/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 100, 31, 35, 51, 102, 44], ⟨468, true, (1511/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 101, 32, 36, 60, 59, 90], ⟨678, true, (135703/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [87, 101, 115, 28, 114, 47, 95], ⟨179, true, (32473/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 95, 30, 116, 58, 33], ⟨357, true, (144803/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 96, 31, 117, 55, 102, 3], ⟨478, true, (142933/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 97, 32, 118, 59, 5], ⟨578, true, (40899/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [90, 6, 117, 23, 90], ⟨56, false, (543569/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, false, (543569/1000000)⟩, ⟨578, true, (40899/250000)⟩, ⟨478, true, (142933/1000000)⟩, ⟨357, true, (144803/1000000)⟩, ⟨179, true, (32473/250000)⟩, ⟨678, true, (135703/1000000)⟩, ⟨468, true, (1511/10000)⟩, ⟨568, true, (119963/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [91, 7, 118, 24, 89, 17], ⟨689, false, (82089/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [92, 2, 67, 121, 92], ⟨78, false, (619899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [92, 99, 120, 43, 28, 21, 107], ⟨456, true, (72149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 8, 121, 37, 126, 59, 120], ⟨236, true, (126399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [92, 1, 118, 119, 120, 25], ⟨126, true, (4693/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [93, 2, 119, 120, 65, 25], ⟨269, true, (175777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [93, 20, 1, 121, 123, 115, 60], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [92, 104, 39, 2, 62, 26, 112], ⟨456, true, (145413/1000000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (145413/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (175777/1000000)⟩, ⟨126, true, (4693/31250)⟩, ⟨236, true, (126399/1000000)⟩, ⟨456, true, (72149/500000)⟩, ⟨78, false, (619899/1000000)⟩, ⟨689, false, (82089/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨456, true, (145413/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (175777/1000000)⟩, ⟨126, true, (4693/31250)⟩, ⟨236, true, (126399/1000000)⟩, ⟨78, false, (619899/1000000)⟩, ⟨689, false, (82089/200000)⟩, ⟨56, false, (543569/1000000)⟩, ⟨578, true, (40899/250000)⟩, ⟨478, true, (142933/1000000)⟩, ⟨357, true, (144803/1000000)⟩, ⟨179, true, (32473/250000)⟩, ⟨468, true, (1511/10000)⟩, ⟨568, true, (119963/500000)⟩, ⟨157, true, (18799/200000)⟩, ⟨169, true, (193709/1000000)⟩, ⟨345, false, (149077/500000)⟩, ⟨135, false, (874711/1000000)⟩, ⟨134, false, (180071/250000)⟩, ⟨146, true, (188699/1000000)⟩, ⟨234, true, (168973/1000000)⟩, ⟨59, true, (67/500)⟩, ⟨156, true, (160723/500000)⟩, ⟨18, true, (161281/500000)⟩, ⟨56, true, (336609/1000000)⟩, ⟨49, true, (96443/250000)⟩, ⟨45, true, (321631/1000000)⟩, ⟨25, true, (415859/1000000)⟩, ⟨379, true, (8271/62500)⟩, ⟨689, true, (193891/1000000)⟩, ⟨268, true, (110271/1000000)⟩, ⟨346, true, (37513/250000)⟩, ⟨356, true, (9709/62500)⟩, ⟨38, true, (103913/1000000)⟩, ⟨14, true, (29/160)⟩, ⟨345, true, (125289/1000000)⟩, ⟨389, true, (107013/500000)⟩, ⟨489, true, (160519/500000)⟩, ⟨149, true, (155271/500000)⟩, ⟨139, true, (177619/500000)⟩, ⟨138, true, (59747/200000)⟩, ⟨48, true, (330487/1000000)⟩, ⟨135, true, (350923/500000)⟩, ⟨249, true, (70399/100000)⟩, ⟨58, true, (728509/1000000)⟩, ⟨167, true, (13473/100000)⟩, ⟨156, false, (497/800)⟩, ⟨37, false, (627687/1000000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 31, 32, 33, 34, 36, 37, 39, 40, 44, 45, 48, 51, 52, 55, 59, 60, 61, 62, 66, 67, 68, 69, 71, 76, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [58, 69, 30, 3, 43, 38, 37], ⟨469, true, (2861/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 30, 3, 31, 94, 24, 91], ⟨16, true, (139037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [19, 24, 82, 34, 18, 56], ⟨456, false, (331867/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [59, 72, 4, 83, 31, 14, 71], ⟨679, true, (13417/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 18, 79, 82, 96, 28, 2], ⟨67, true, (156761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 19, 80, 83, 46, 49, 28], ⟨78, true, (51711/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [60, 20, 81, 84, 18, 19, 75], ⟨678, true, (13827/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [60, 18, 80, 82, 25, 62], ⟨137, false, (293847/500000)⟩⟩]
def state22 : List Endpoint := [⟨137, false, (293847/500000)⟩, ⟨678, true, (13827/100000)⟩, ⟨78, true, (51711/125000)⟩, ⟨67, true, (156761/1000000)⟩, ⟨679, true, (13417/125000)⟩, ⟨456, false, (331867/1000000)⟩, ⟨16, true, (139037/1000000)⟩, ⟨469, true, (2861/8000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [61, 19, 81, 83, 89, 48, 44], ⟨378, true, (150723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [61, 77, 82, 18, 43, 32, 99], ⟨17, true, (136311/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [56, 55, 81, 24, 45, 92, 41], ⟨347, true, (39347/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 79, 81, 19, 53, 51, 50], ⟨137, true, (45807/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 80, 82, 20, 44, 13, 91], ⟨367, true, (104343/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 81, 83, 21, 35, 82, 28], ⟨167, true, (73831/500000)⟩⟩, ⟨.polynomial 53, [1, 85], ⟨35, true, (704193/1000000)⟩⟩, ⟨.polynomial 54, [86, 8], ⟨58, true, (18453/25000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (18453/25000)⟩, ⟨35, true, (704193/1000000)⟩, ⟨167, true, (73831/500000)⟩, ⟨367, true, (104343/1000000)⟩, ⟨137, true, (45807/125000)⟩, ⟨347, true, (39347/200000)⟩, ⟨17, true, (136311/1000000)⟩, ⟨378, true, (150723/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [99, 12], ⟨249, true, (353593/500000)⟩⟩, ⟨.polynomial 56, [4, 88], ⟨135, true, (704193/1000000)⟩⟩, ⟨.polynomial 57, [110, 107, 30], ⟨48, true, (3371/10000)⟩⟩, ⟨.polynomial 58, [110, 14, 90], ⟨56, true, (342761/1000000)⟩⟩, ⟨.polynomial 59, [83, 0, 109], ⟨568, false, (220367/500000)⟩⟩, ⟨.polynomial 60, [19, 110, 90], ⟨18, true, (325037/1000000)⟩⟩, ⟨.polynomial 61, [26, 107, 54], ⟨235, true, (374743/1000000)⟩⟩, ⟨.polynomial 62, [27, 106, 10], ⟨237, true, (161871/500000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (161871/500000)⟩, ⟨235, true, (374743/1000000)⟩, ⟨18, true, (325037/1000000)⟩, ⟨568, false, (220367/500000)⟩, ⟨56, true, (342761/1000000)⟩, ⟨48, true, (3371/10000)⟩, ⟨135, true, (704193/1000000)⟩, ⟨249, true, (353593/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [110, 109, 24], ⟨245, true, (331413/1000000)⟩⟩, ⟨.polynomial 65, [14, 53, 98], ⟨349, true, (422071/1000000)⟩⟩, ⟨.polynomial 66, [36, 54, 96], ⟨359, true, (370139/1000000)⟩⟩, ⟨.polynomial 67, [107, 28, 96], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 68, [108, 107, 43], ⟨139, true, (379709/1000000)⟩⟩, ⟨.polynomial 69, [104, 102, 40], ⟨149, true, (78973/250000)⟩⟩, ⟨.polynomial 70, [39, 103, 98], ⟨489, true, (328933/1000000)⟩⟩, ⟨.polynomial 71, [45, 102, 17], ⟨156, true, (334657/1000000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (334657/1000000)⟩, ⟨489, true, (328933/1000000)⟩, ⟨149, true, (78973/250000)⟩, ⟨139, true, (379709/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (370139/1000000)⟩, ⟨349, true, (422071/1000000)⟩, ⟨245, true, (331413/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [103, 102, 28], ⟨569, true, (36667/125000)⟩⟩, ⟨.polynomial 96, [41, 103, 101], ⟨589, true, (87399/250000)⟩⟩, ⟨.polynomial 4, [128, 18, 61, 67, 100], ⟨28, true, (6381/50000)⟩⟩, ⟨.polynomial 6, [19, 125, 56, 13, 97], ⟨15, true, (12801/100000)⟩⟩, ⟨.polynomial 10, [71, 8, 117, 18, 54], ⟨358, true, (143249/1000000)⟩⟩, ⟨.polynomial 74, [118, 8, 11, 9, 55], ⟨389, true, (45061/200000)⟩⟩, ⟨.polynomial 76, [58, 115, 13, 119, 54], ⟨248, true, (1951/12500)⟩⟩, ⟨.polynomial 12, [24, 123, 130, 16, 106], ⟨357, true, (145421/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (145421/1000000)⟩, ⟨248, true, (1951/12500)⟩, ⟨389, true, (45061/200000)⟩, ⟨358, true, (143249/1000000)⟩, ⟨15, true, (12801/100000)⟩, ⟨28, true, (6381/50000)⟩, ⟨589, true, (87399/250000)⟩, ⟨569, true, (36667/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨357, true, (145421/1000000)⟩, ⟨248, true, (1951/12500)⟩, ⟨389, true, (45061/200000)⟩, ⟨358, true, (143249/1000000)⟩, ⟨15, true, (12801/100000)⟩, ⟨28, true, (6381/50000)⟩, ⟨589, true, (87399/250000)⟩, ⟨569, true, (36667/125000)⟩, ⟨156, true, (334657/1000000)⟩, ⟨489, true, (328933/1000000)⟩, ⟨149, true, (78973/250000)⟩, ⟨139, true, (379709/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (370139/1000000)⟩, ⟨245, true, (331413/1000000)⟩, ⟨237, true, (161871/500000)⟩, ⟨235, true, (374743/1000000)⟩, ⟨18, true, (325037/1000000)⟩, ⟨568, false, (220367/500000)⟩, ⟨56, true, (342761/1000000)⟩, ⟨48, true, (3371/10000)⟩, ⟨135, true, (704193/1000000)⟩, ⟨249, true, (353593/500000)⟩, ⟨58, true, (18453/25000)⟩, ⟨35, true, (704193/1000000)⟩, ⟨167, true, (73831/500000)⟩, ⟨367, true, (104343/1000000)⟩, ⟨137, true, (45807/125000)⟩, ⟨17, true, (136311/1000000)⟩, ⟨378, true, (150723/1000000)⟩, ⟨137, false, (293847/500000)⟩, ⟨78, true, (51711/125000)⟩, ⟨456, false, (331867/1000000)⟩, ⟨469, true, (2861/8000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (126399/1000000)⟩, ⟨78, false, (619899/1000000)⟩, ⟨689, false, (82089/200000)⟩, ⟨56, false, (543569/1000000)⟩, ⟨478, true, (142933/1000000)⟩, ⟨179, true, (32473/250000)⟩, ⟨468, true, (1511/10000)⟩, ⟨568, true, (119963/500000)⟩, ⟨169, true, (193709/1000000)⟩, ⟨135, false, (874711/1000000)⟩, ⟨134, false, (180071/250000)⟩, ⟨146, true, (188699/1000000)⟩, ⟨49, true, (96443/250000)⟩, ⟨45, true, (321631/1000000)⟩, ⟨25, true, (415859/1000000)⟩, ⟨356, true, (9709/62500)⟩, ⟨37, false, (627687/1000000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 37, 39, 41, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 58, 59, 65, 66, 67, 72, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 97, [24, 79, 48, 3, 66], ⟨345, true, (127283/1000000)⟩⟩, ⟨.polynomial 77, [5, 1, 94, 22, 70], ⟨157, true, (23989/250000)⟩⟩, ⟨.polynomial 78, [26, 75, 95, 52, 40], ⟨357, true, (147059/1000000)⟩⟩, ⟨.polynomial 79, [96, 45, 26, 76, 41], ⟨578, true, (33467/200000)⟩⟩, ⟨.polynomial 16, [21, 14, 96, 80, 57], ⟨14, true, (4659/25000)⟩⟩, ⟨.polynomial 81, [24, 39, 96, 55, 23], ⟨36, true, (61041/500000)⟩⟩, ⟨.polynomial 82, [25, 77, 97, 14, 24], ⟨16, true, (142943/1000000)⟩⟩, ⟨.polynomial 98, [95, 14, 94, 40, 39], ⟨269, true, (9121/50000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (9121/50000)⟩, ⟨16, true, (142943/1000000)⟩, ⟨36, true, (61041/500000)⟩, ⟨14, true, (4659/25000)⟩, ⟨578, true, (33467/200000)⟩, ⟨357, true, (147059/1000000)⟩, ⟨157, true, (23989/250000)⟩, ⟨345, true, (127283/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [13, 11, 31, 98, 70], ⟨38, true, (106489/1000000)⟩⟩, ⟨.polynomial 85, [83, 3, 20, 28, 22, 2, 53], ⟨69, true, (111129/500000)⟩⟩, ⟨.polynomial 86, [83, 1, 36, 33, 7, 101, 46], ⟨356, true, (4057/25000)⟩⟩, ⟨.polynomial 87, [12, 92, 20, 46, 33, 45, 71], ⟨346, true, (39161/250000)⟩⟩, ⟨.polynomial 27, [61, 89, 98, 7, 105, 101, 70], ⟨27, true, (118407/500000)⟩⟩, ⟨.polynomial 28, [32, 90, 86, 8, 106, 59, 71], ⟨67, true, (158017/1000000)⟩⟩, ⟨.polynomial 29, [18, 53, 31, 94, 37, 91, 69], ⟨47, true, (140069/1000000)⟩⟩, ⟨.polynomial 99, [111, 13, 31, 43, 64, 42, 84], ⟨127, true, (30291/125000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (30291/125000)⟩, ⟨47, true, (140069/1000000)⟩, ⟨67, true, (158017/1000000)⟩, ⟨27, true, (118407/500000)⟩, ⟨346, true, (39161/250000)⟩, ⟨356, true, (4057/25000)⟩, ⟨69, true, (111129/500000)⟩, ⟨38, true, (106489/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 89, [112, 58, 32, 107, 65, 50, 85], ⟨268, true, (1197/10000)⟩⟩, ⟨.polynomial 100, [27, 108, 109, 58, 64, 88, 54], ⟨14, true, (96611/500000)⟩⟩, ⟨.polynomial 90, [94, 99, 30, 51, 101, 61, 63], ⟨689, true, (210349/1000000)⟩⟩, ⟨.polynomial 91, [23, 89, 36, 91, 42, 59, 74], ⟨79, true, (164981/1000000)⟩⟩, ⟨.polynomial 33, [41, 90, 32, 92, 23, 60, 75], ⟨379, true, (133977/1000000)⟩⟩, ⟨.polynomial 101, [35, 2, 108, 30, 109, 27, 81], ⟨456, true, (15153/100000)⟩⟩, ⟨.polynomial 34, [9, 115, 108], ⟨25, true, (211407/500000)⟩⟩, ⟨.polynomial 92, [17, 9, 49], ⟨37, true, (192221/500000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (192221/500000)⟩, ⟨25, true, (211407/500000)⟩, ⟨456, true, (15153/100000)⟩, ⟨379, true, (133977/1000000)⟩, ⟨79, true, (164981/1000000)⟩, ⟨689, true, (210349/1000000)⟩, ⟨14, true, (96611/500000)⟩, ⟨268, true, (1197/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨37, true, (192221/500000)⟩, ⟨25, true, (211407/500000)⟩, ⟨456, true, (15153/100000)⟩, ⟨379, true, (133977/1000000)⟩, ⟨79, true, (164981/1000000)⟩, ⟨689, true, (210349/1000000)⟩, ⟨14, true, (96611/500000)⟩, ⟨268, true, (1197/10000)⟩, ⟨127, true, (30291/125000)⟩, ⟨47, true, (140069/1000000)⟩, ⟨67, true, (158017/1000000)⟩, ⟨346, true, (39161/250000)⟩, ⟨356, true, (4057/25000)⟩, ⟨69, true, (111129/500000)⟩, ⟨38, true, (106489/1000000)⟩, ⟨269, true, (9121/50000)⟩, ⟨16, true, (142943/1000000)⟩, ⟨36, true, (61041/500000)⟩, ⟨578, true, (33467/200000)⟩, ⟨357, true, (147059/1000000)⟩, ⟨157, true, (23989/250000)⟩, ⟨345, true, (127283/1000000)⟩, ⟨389, true, (45061/200000)⟩, ⟨358, true, (143249/1000000)⟩, ⟨15, true, (12801/100000)⟩, ⟨569, true, (36667/125000)⟩, ⟨489, true, (328933/1000000)⟩, ⟨149, true, (78973/250000)⟩, ⟨139, true, (379709/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨237, true, (161871/500000)⟩, ⟨48, true, (3371/10000)⟩, ⟨135, true, (704193/1000000)⟩, ⟨249, true, (353593/500000)⟩, ⟨58, true, (18453/25000)⟩, ⟨35, true, (704193/1000000)⟩, ⟨167, true, (73831/500000)⟩, ⟨367, true, (104343/1000000)⟩, ⟨378, true, (150723/1000000)⟩, ⟨137, false, (293847/500000)⟩, ⟨78, true, (51711/125000)⟩, ⟨236, true, (126399/1000000)⟩, ⟨56, false, (543569/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨157, false, (236467/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (42992586083/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 31, 33, 34, 35, 36, 39, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 59, 62, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [9, 84, 71], ⟨45, true, (326069/1000000)⟩⟩, ⟨.polynomial 93, [10, 5, 67], ⟨49, true, (7961/20000)⟩⟩, ⟨.polynomial 36, [86, 12, 66], ⟨56, true, (344017/1000000)⟩⟩, ⟨.polynomial 37, [19, 85, 65], ⟨18, true, (328943/1000000)⟩⟩, ⟨.polynomial 39, [45, 82, 16], ⟨235, true, (381679/1000000)⟩⟩, ⟨.polynomial 102, [84, 83, 7], ⟨245, true, (33753/100000)⟩⟩, ⟨.polynomial 94, [83, 14, 26], ⟨125, true, (107821/250000)⟩⟩, ⟨.polynomial 95, [78, 75, 27], ⟨145, true, (70489/250000)⟩⟩]
def state30 : List Endpoint := [⟨145, true, (70489/250000)⟩, ⟨125, true, (107821/250000)⟩, ⟨245, true, (33753/100000)⟩, ⟨235, true, (381679/1000000)⟩, ⟨18, true, (328943/1000000)⟩, ⟨56, true, (344017/1000000)⟩, ⟨49, true, (7961/20000)⟩, ⟨45, true, (326069/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [28, 72, 44], ⟨156, true, (168309/500000)⟩⟩, ⟨.polynomial 47, [27, 72, 70], ⟨589, true, (70667/200000)⟩⟩, ⟨.polynomial 48, [35, 52], ⟨59, true, (2148/15625)⟩⟩, ⟨.polynomial 49, [6, 66], ⟨234, true, (17479/100000)⟩⟩, ⟨.polynomial 50, [3, 61], ⟨146, true, (39521/200000)⟩⟩, ⟨.polynomial 51, [5], ⟨134, false, (179511/250000)⟩⟩, ⟨.polynomial 52, [35], ⟨135, false, (872717/1000000)⟩⟩, ⟨.polynomial 52, [47], ⟨345, false, (295807/1000000)⟩⟩]
def state31 : List Endpoint := [⟨345, false, (295807/1000000)⟩, ⟨135, false, (872717/1000000)⟩, ⟨134, false, (179511/250000)⟩, ⟨146, true, (39521/200000)⟩, ⟨234, true, (17479/100000)⟩, ⟨59, true, (2148/15625)⟩, ⟨589, true, (70667/200000)⟩, ⟨156, true, (168309/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 28, 13, 33, 99, 44, 81], ⟨169, true, (205531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 36, 101, 17, 41, 49], ⟨157, true, (19239/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [61, 55, 28, 35, 52, 41, 36], ⟨568, true, (246821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [78, 91, 32, 36, 50, 93, 45], ⟨468, true, (31017/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [79, 92, 33, 37, 60, 58, 81], ⟨678, true, (28883/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 92, 105, 30, 104, 48, 86], ⟨179, true, (130799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [64, 86, 32, 106, 57, 34], ⟨357, true, (74123/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 87, 33, 107, 54, 93, 3], ⟨478, true, (29077/200000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (29077/200000)⟩, ⟨357, true, (74123/500000)⟩, ⟨179, true, (130799/1000000)⟩, ⟨678, true, (28883/200000)⟩, ⟨468, true, (31017/200000)⟩, ⟨568, true, (246821/1000000)⟩, ⟨157, true, (19239/200000)⟩, ⟨169, true, (205531/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 88, 34, 108, 58, 5], ⟨578, true, (84257/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [67, 89, 35, 109, 21, 71, 87], ⟨178, false, (119521/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [83, 7, 108, 23, 83], ⟨56, false, (268337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [84, 8, 109, 24, 83, 17], ⟨689, false, (401987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [85, 3, 68, 112, 85], ⟨78, false, (614981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 111, 39, 116, 59, 110], ⟨236, true, (127893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [85, 32, 108, 109, 110, 23], ⟨126, true, (18969/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 18, 0, 110, 112, 105, 60], ⟨368, true, (115051/1000000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (115051/1000000)⟩, ⟨126, true, (18969/125000)⟩, ⟨236, true, (127893/1000000)⟩, ⟨78, false, (614981/1000000)⟩, ⟨689, false, (401987/1000000)⟩, ⟨56, false, (268337/500000)⟩, ⟨178, false, (119521/250000)⟩, ⟨578, true, (84257/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [84, 94, 39, 1, 65, 59, 58], ⟨469, true, (14529/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [84, 38, 48, 40, 27, 103, 102], ⟨456, true, (37921/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [73, 70, 71, 107, 19, 78], ⟨156, false, (308543/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [85, 97, 3, 108, 38, 13, 96], ⟨679, true, (53909/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [85, 18, 104, 107, 121, 33, 52], ⟨67, true, (39813/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [86, 19, 105, 108, 68, 71, 33], ⟨78, true, (210437/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [86, 16, 104, 106, 112, 67, 60], ⟨378, true, (76543/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [86, 100, 105, 15, 45, 35, 122], ⟨17, true, (138813/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (138813/1000000)⟩, ⟨378, true, (76543/500000)⟩, ⟨78, true, (210437/500000)⟩, ⟨67, true, (39813/250000)⟩, ⟨679, true, (53909/500000)⟩, ⟨156, false, (308543/500000)⟩, ⟨456, true, (37921/250000)⟩, ⟨469, true, (14529/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (138813/1000000)⟩, ⟨378, true, (76543/500000)⟩, ⟨78, true, (210437/500000)⟩, ⟨67, true, (39813/250000)⟩, ⟨679, true, (53909/500000)⟩, ⟨156, false, (308543/500000)⟩, ⟨456, true, (37921/250000)⟩, ⟨469, true, (14529/40000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127893/1000000)⟩, ⟨78, false, (614981/1000000)⟩, ⟨689, false, (401987/1000000)⟩, ⟨56, false, (268337/500000)⟩, ⟨178, false, (119521/250000)⟩, ⟨578, true, (84257/500000)⟩, ⟨478, true, (29077/200000)⟩, ⟨357, true, (74123/500000)⟩, ⟨179, true, (130799/1000000)⟩, ⟨678, true, (28883/200000)⟩, ⟨468, true, (31017/200000)⟩, ⟨568, true, (246821/1000000)⟩, ⟨157, true, (19239/200000)⟩, ⟨169, true, (205531/1000000)⟩, ⟨345, false, (295807/1000000)⟩, ⟨135, false, (872717/1000000)⟩, ⟨134, false, (179511/250000)⟩, ⟨146, true, (39521/200000)⟩, ⟨234, true, (17479/100000)⟩, ⟨59, true, (2148/15625)⟩, ⟨156, true, (168309/500000)⟩, ⟨18, true, (328943/1000000)⟩, ⟨49, true, (7961/20000)⟩, ⟨45, true, (326069/1000000)⟩, ⟨25, true, (211407/500000)⟩, ⟨379, true, (133977/1000000)⟩, ⟨14, true, (96611/500000)⟩, ⟨346, true, (39161/250000)⟩, ⟨356, true, (4057/25000)⟩, ⟨38, true, (106489/1000000)⟩, ⟨345, true, (127283/1000000)⟩, ⟨139, true, (379709/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨135, true, (704193/1000000)⟩, ⟨167, true, (73831/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 36, 38, 39, 41, 43, 46, 51, 52, 54, 61, 68, 69, 72, 76, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 43, 63, 21, 39, 73, 36], ⟨347, true, (49929/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 61, 63, 15, 43, 42, 41], ⟨137, true, (374451/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 62, 64, 16, 39, 10, 72], ⟨367, true, (26327/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 63, 65, 17, 32, 64, 25], ⟨167, true, (153311/1000000)⟩⟩, ⟨.polynomial 53, [1, 67], ⟨35, true, (352579/500000)⟩⟩, ⟨.polynomial 54, [68, 23], ⟨58, true, (148853/200000)⟩⟩, ⟨.polynomial 55, [80, 10], ⟨249, true, (176917/250000)⟩⟩, ⟨.polynomial 56, [4, 70], ⟨135, true, (352579/500000)⟩⟩]
def state35 : List Endpoint := [⟨135, true, (352579/500000)⟩, ⟨249, true, (176917/250000)⟩, ⟨58, true, (148853/200000)⟩, ⟨35, true, (352579/500000)⟩, ⟨167, true, (153311/1000000)⟩, ⟨367, true, (26327/250000)⟩, ⟨137, true, (374451/1000000)⟩, ⟨347, true, (49929/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [91, 88, 27], ⟨48, true, (68217/200000)⟩⟩, ⟨.polynomial 58, [91, 12, 72], ⟨56, true, (86313/250000)⟩⟩, ⟨.polynomial 59, [66, 0, 90], ⟨568, false, (438243/1000000)⟩⟩, ⟨.polynomial 61, [20, 87, 48], ⟨235, true, (383173/1000000)⟩⟩, ⟨.polynomial 62, [21, 86, 9], ⟨237, true, (326201/1000000)⟩⟩, ⟨.polynomial 63, [90, 89, 19], ⟨245, true, (84421/250000)⟩⟩, ⟨.polynomial 65, [13, 48, 79], ⟨349, true, (426693/1000000)⟩⟩, ⟨.polynomial 66, [31, 49, 77], ⟨359, true, (375223/1000000)⟩⟩]
def state36 : List Endpoint := [⟨359, true, (375223/1000000)⟩, ⟨349, true, (426693/1000000)⟩, ⟨245, true, (84421/250000)⟩, ⟨237, true, (326201/1000000)⟩, ⟨235, true, (383173/1000000)⟩, ⟨568, false, (438243/1000000)⟩, ⟨56, true, (86313/250000)⟩, ⟨48, true, (68217/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [87, 24, 77], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 68, [88, 87, 39], ⟨139, true, (391531/1000000)⟩⟩, ⟨.polynomial 69, [85, 83, 35], ⟨149, true, (316799/1000000)⟩⟩, ⟨.polynomial 70, [34, 84, 79], ⟨489, true, (66277/200000)⟩⟩, ⟨.polynomial 71, [41, 83, 16], ⟨156, true, (171253/500000)⟩⟩, ⟨.polynomial 96, [35, 83, 81], ⟨589, true, (177257/500000)⟩⟩, ⟨.polynomial 4, [107, 16, 55, 60, 81], ⟨28, true, (130339/1000000)⟩⟩, ⟨.polynomial 6, [17, 104, 51, 53, 78], ⟨15, true, (65281/500000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (65281/500000)⟩, ⟨28, true, (130339/1000000)⟩, ⟨589, true, (177257/500000)⟩, ⟨156, true, (171253/500000)⟩, ⟨489, true, (66277/200000)⟩, ⟨149, true, (316799/1000000)⟩, ⟨139, true, (391531/1000000)⟩, ⟨138, true, (301051/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 10, [63, 7, 96, 16, 49], ⟨358, true, (18087/125000)⟩⟩, ⟨.polynomial 74, [97, 7, 10, 8, 50], ⟨389, true, (28701/125000)⟩⟩, ⟨.polynomial 76, [53, 94, 12, 98, 49], ⟨248, true, (80559/500000)⟩⟩, ⟨.polynomial 97, [22, 95, 59, 2, 83], ⟨345, true, (128649/1000000)⟩⟩, ⟨.polynomial 77, [4, 44, 110, 20, 87], ⟨157, true, (96903/1000000)⟩⟩, ⟨.polynomial 78, [24, 92, 111, 66, 41], ⟨357, true, (150317/1000000)⟩⟩, ⟨.polynomial 79, [112, 50, 24, 93, 42], ⟨578, true, (5367/31250)⟩⟩, ⟨.polynomial 81, [21, 39, 111, 68, 20], ⟨36, true, (5003/40000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (5003/40000)⟩, ⟨578, true, (5367/31250)⟩, ⟨357, true, (150317/1000000)⟩, ⟨157, true, (96903/1000000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨248, true, (80559/500000)⟩, ⟨389, true, (28701/125000)⟩, ⟨358, true, (18087/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [22, 93, 112, 11, 21], ⟨16, true, (145949/1000000)⟩⟩, ⟨.polynomial 83, [10, 8, 27, 112, 85], ⟨38, true, (53949/500000)⟩⟩, ⟨.polynomial 85, [98, 2, 16, 24, 18, 1, 58], ⟨69, true, (23097/100000)⟩⟩, ⟨.polynomial 86, [98, 1, 32, 29, 5, 115, 45], ⟨356, true, (83247/500000)⟩⟩, ⟨.polynomial 87, [9, 106, 16, 45, 29, 44, 86], ⟨346, true, (158339/1000000)⟩⟩, ⟨.polynomial 27, [70, 104, 112, 72, 119, 115, 85], ⟨27, true, (14991/62500)⟩⟩, ⟨.polynomial 28, [28, 105, 101, 73, 120, 64, 86], ⟨67, true, (162037/1000000)⟩⟩, ⟨.polynomial 29, [15, 54, 69, 108, 33, 106, 85], ⟨47, true, (28401/200000)⟩⟩]
def state39 : List Endpoint := [⟨47, true, (28401/200000)⟩, ⟨67, true, (162037/1000000)⟩, ⟨27, true, (14991/62500)⟩, ⟨346, true, (158339/1000000)⟩, ⟨356, true, (83247/500000)⟩, ⟨69, true, (23097/100000)⟩, ⟨38, true, (53949/500000)⟩, ⟨16, true, (145949/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨47, true, (28401/200000)⟩, ⟨67, true, (162037/1000000)⟩, ⟨27, true, (14991/62500)⟩, ⟨346, true, (158339/1000000)⟩, ⟨356, true, (83247/500000)⟩, ⟨69, true, (23097/100000)⟩, ⟨38, true, (53949/500000)⟩, ⟨16, true, (145949/1000000)⟩, ⟨36, true, (5003/40000)⟩, ⟨578, true, (5367/31250)⟩, ⟨357, true, (150317/1000000)⟩, ⟨157, true, (96903/1000000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨389, true, (28701/125000)⟩, ⟨358, true, (18087/125000)⟩, ⟨15, true, (65281/500000)⟩, ⟨589, true, (177257/500000)⟩, ⟨489, true, (66277/200000)⟩, ⟨149, true, (316799/1000000)⟩, ⟨139, true, (391531/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨245, true, (84421/250000)⟩, ⟨237, true, (326201/1000000)⟩, ⟨235, true, (383173/1000000)⟩, ⟨48, true, (68217/200000)⟩, ⟨135, true, (352579/500000)⟩, ⟨249, true, (176917/250000)⟩, ⟨58, true, (148853/200000)⟩, ⟨35, true, (352579/500000)⟩, ⟨167, true, (153311/1000000)⟩, ⟨367, true, (26327/250000)⟩, ⟨137, true, (374451/1000000)⟩, ⟨17, true, (138813/1000000)⟩, ⟨378, true, (76543/500000)⟩, ⟨78, true, (210437/500000)⟩, ⟨469, true, (14529/40000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (127893/1000000)⟩, ⟨689, false, (401987/1000000)⟩, ⟨56, false, (268337/500000)⟩, ⟨178, false, (119521/250000)⟩, ⟨179, true, (130799/1000000)⟩, ⟨468, true, (31017/200000)⟩, ⟨568, true, (246821/1000000)⟩, ⟨169, true, (205531/1000000)⟩, ⟨134, false, (179511/250000)⟩, ⟨18, true, (328943/1000000)⟩, ⟨49, true, (7961/20000)⟩, ⟨25, true, (211407/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 47, 48, 49, 51, 52, 53, 57, 59, 60, 62, 65, 70, 71, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 99, [90, 11, 23, 32, 48, 31, 64], ⟨127, true, (125799/500000)⟩⟩, ⟨.polynomial 89, [91, 44, 24, 86, 49, 37, 65], ⟨268, true, (15293/125000)⟩⟩, ⟨.polynomial 100, [20, 87, 88, 44, 49, 68, 40], ⟨14, true, (201259/1000000)⟩⟩, ⟨.polynomial 90, [74, 78, 23, 38, 80, 47, 48], ⟨689, true, (42999/200000)⟩⟩, ⟨.polynomial 103, [19, 69, 73, 38, 90, 13, 44], ⟨59, true, (140677/1000000)⟩⟩, ⟨.polynomial 91, [20, 70, 51, 72, 32, 46, 56], ⟨79, true, (8373/50000)⟩⟩, ⟨.polynomial 33, [31, 71, 26, 73, 20, 47, 57], ⟨379, true, (13449/100000)⟩⟩, ⟨.polynomial 101, [28, 3, 88, 24, 89, 23, 62], ⟨456, true, (155607/1000000)⟩⟩]
def state40 : List Endpoint := [⟨456, true, (155607/1000000)⟩, ⟨379, true, (13449/100000)⟩, ⟨79, true, (8373/50000)⟩, ⟨59, true, (140677/1000000)⟩, ⟨689, true, (42999/200000)⟩, ⟨14, true, (201259/1000000)⟩, ⟨268, true, (15293/125000)⟩, ⟨127, true, (125799/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [10, 95, 88], ⟨25, true, (6654/15625)⟩⟩, ⟨.polynomial 92, [17, 10, 39], ⟨37, true, (19621/50000)⟩⟩, ⟨.polynomial 35, [10, 97, 84], ⟨45, true, (65601/200000)⟩⟩, ⟨.polynomial 93, [11, 5, 81], ⟨49, true, (80493/200000)⟩⟩, ⟨.polynomial 36, [99, 13, 80], ⟨56, true, (348037/1000000)⟩⟩, ⟨.polynomial 104, [0, 74, 98], ⟨568, false, (217729/500000)⟩⟩, ⟨.polynomial 37, [21, 99, 80], ⟨18, true, (331949/1000000)⟩⟩, ⟨.polynomial 39, [52, 96, 19], ⟨235, true, (387387/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (387387/1000000)⟩, ⟨18, true, (331949/1000000)⟩, ⟨568, false, (217729/500000)⟩, ⟨56, true, (348037/1000000)⟩, ⟨49, true, (80493/200000)⟩, ⟨45, true, (65601/200000)⟩, ⟨37, true, (19621/50000)⟩, ⟨25, true, (6654/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 102, [98, 97, 8], ⟨245, true, (341607/1000000)⟩⟩, ⟨.polynomial 94, [97, 16, 28], ⟨125, true, (441501/1000000)⟩⟩, ⟨.polynomial 95, [92, 90, 29], ⟨145, true, (282903/1000000)⟩⟩, ⟨.polynomial 46, [30, 87, 48], ⟨156, true, (171607/500000)⟩⟩, ⟨.polynomial 47, [29, 87, 85], ⟨589, true, (22359/62500)⟩⟩, ⟨.polynomial 49, [5, 80], ⟨234, true, (44351/250000)⟩⟩, ⟨.polynomial 50, [2, 75], ⟨146, true, (201477/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (717097/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (717097/1000000)⟩, ⟨146, true, (201477/1000000)⟩, ⟨234, true, (44351/250000)⟩, ⟨589, true, (22359/62500)⟩, ⟨156, true, (171607/500000)⟩, ⟨145, true, (282903/1000000)⟩, ⟨125, true, (441501/1000000)⟩, ⟨245, true, (341607/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [36], ⟨135, false, (871351/1000000)⟩⟩, ⟨.polynomial 52, [50], ⟨345, false, (147421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 30, 13, 34, 112, 45, 95], ⟨169, true, (10577/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [91, 37, 114, 17, 42, 52], ⟨157, true, (97211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [77, 58, 29, 36, 55, 42, 37], ⟨568, true, (62669/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 104, 34, 37, 53, 106, 46], ⟨468, true, (9797/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 105, 35, 38, 64, 63, 95], ⟨678, true, (29297/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [93, 105, 118, 31, 117, 49, 100], ⟨179, true, (130953/1000000)⟩⟩]
def state43 : List Endpoint := [⟨179, true, (130953/1000000)⟩, ⟨678, true, (29297/200000)⟩, ⟨468, true, (9797/62500)⟩, ⟨568, true, (62669/250000)⟩, ⟨157, true, (97211/1000000)⟩, ⟨169, true, (10577/50000)⟩, ⟨345, false, (147421/500000)⟩, ⟨135, false, (871351/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨179, true, (130953/1000000)⟩, ⟨678, true, (29297/200000)⟩, ⟨468, true, (9797/62500)⟩, ⟨568, true, (62669/250000)⟩, ⟨157, true, (97211/1000000)⟩, ⟨169, true, (10577/50000)⟩, ⟨345, false, (147421/500000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (717097/1000000)⟩, ⟨146, true, (201477/1000000)⟩, ⟨234, true, (44351/250000)⟩, ⟨589, true, (22359/62500)⟩, ⟨156, true, (171607/500000)⟩, ⟨125, true, (441501/1000000)⟩, ⟨245, true, (341607/1000000)⟩, ⟨18, true, (331949/1000000)⟩, ⟨568, false, (217729/500000)⟩, ⟨56, true, (348037/1000000)⟩, ⟨49, true, (80493/200000)⟩, ⟨45, true, (65601/200000)⟩, ⟨25, true, (6654/15625)⟩, ⟨456, true, (155607/1000000)⟩, ⟨379, true, (13449/100000)⟩, ⟨59, true, (140677/1000000)⟩, ⟨14, true, (201259/1000000)⟩, ⟨268, true, (15293/125000)⟩, ⟨67, true, (162037/1000000)⟩, ⟨346, true, (158339/1000000)⟩, ⟨356, true, (83247/500000)⟩, ⟨38, true, (53949/500000)⟩, ⟨345, true, (128649/1000000)⟩, ⟨389, true, (28701/125000)⟩, ⟨489, true, (66277/200000)⟩, ⟨149, true, (316799/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨237, true, (326201/1000000)⟩, ⟨48, true, (68217/200000)⟩, ⟨249, true, (176917/250000)⟩, ⟨58, true, (148853/200000)⟩, ⟨35, true, (352579/500000)⟩, ⟨167, true, (153311/1000000)⟩, ⟨78, true, (210437/500000)⟩, ⟨56, false, (268337/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 33, 35, 36, 38, 44, 45, 49, 50, 52, 54, 56, 58, 59, 60, 61, 66, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [42, 62, 26, 81, 39, 28], ⟨357, true, (18881/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 63, 27, 82, 37, 68, 3], ⟨478, true, (73519/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [44, 64, 28, 83, 40, 5], ⟨578, true, (43103/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [45, 65, 29, 84, 18, 48, 63], ⟨178, false, (236479/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 7, 83, 21, 59], ⟨56, false, (532819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [60, 8, 84, 22, 59, 16], ⟨689, false, (397499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [61, 3, 47, 87, 61], ⟨78, false, (611083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 86, 33, 91, 42, 85], ⟨236, true, (12849/100000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (12849/100000)⟩, ⟨78, false, (611083/1000000)⟩, ⟨689, false, (397499/1000000)⟩, ⟨56, false, (532819/1000000)⟩, ⟨178, false, (236479/500000)⟩, ⟨578, true, (43103/250000)⟩, ⟨478, true, (73519/500000)⟩, ⟨357, true, (18881/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [61, 29, 83, 84, 85, 21], ⟨126, true, (76733/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 18, 0, 85, 87, 80, 43], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [60, 70, 35, 1, 47, 43, 42], ⟨469, true, (364403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 23, 81, 39, 17, 58], ⟨456, false, (327107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 24, 82, 40, 19], ⟨156, false, (611857/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [61, 73, 3, 83, 35, 13, 72], ⟨679, true, (53969/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 18, 80, 82, 50, 52, 29], ⟨78, true, (26551/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [61, 15, 79, 81, 86, 49, 46], ⟨378, true, (30777/200000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (30777/200000)⟩, ⟨78, true, (26551/62500)⟩, ⟨679, true, (53969/500000)⟩, ⟨156, false, (611857/1000000)⟩, ⟨456, false, (327107/1000000)⟩, ⟨469, true, (364403/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨126, true, (76733/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 56, 78, 20, 46, 88, 43], ⟨347, true, (100797/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 76, 78, 14, 45, 7, 86], ⟨367, true, (105879/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 77, 79, 15, 30, 78, 23], ⟨167, true, (156337/1000000)⟩⟩, ⟨.polynomial 53, [1, 81], ⟨35, true, (705729/1000000)⟩⟩, ⟨.polynomial 54, [82, 21], ⟨58, true, (149267/200000)⟩⟩, ⟨.polynomial 55, [94, 7], ⟨249, true, (176947/250000)⟩⟩, ⟨.polynomial 56, [4, 84], ⟨135, true, (705729/1000000)⟩⟩, ⟨.polynomial 57, [105, 102, 25], ⟨48, true, (10711/31250)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (10711/31250)⟩, ⟨135, true, (705729/1000000)⟩, ⟨249, true, (176947/250000)⟩, ⟨58, true, (149267/200000)⟩, ⟨35, true, (705729/1000000)⟩, ⟨167, true, (156337/1000000)⟩, ⟨367, true, (105879/1000000)⟩, ⟨347, true, (100797/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [16, 99, 52], ⟨235, true, (24249/62500)⟩⟩, ⟨.polynomial 62, [17, 98, 7], ⟨237, true, (327369/1000000)⟩⟩, ⟨.polynomial 65, [9, 48, 90], ⟨349, true, (107271/250000)⟩⟩, ⟨.polynomial 66, [26, 49, 88], ⟨359, true, (189269/500000)⟩⟩, ⟨.polynomial 67, [98, 18, 88], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 68, [99, 98, 34], ⟨139, true, (19877/50000)⟩⟩, ⟨.polynomial 69, [96, 94, 30], ⟨149, true, (316953/1000000)⟩⟩, ⟨.polynomial 70, [29, 95, 90], ⟨489, true, (166519/500000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (166519/500000)⟩, ⟨149, true, (316953/1000000)⟩, ⟨139, true, (19877/50000)⟩, ⟨138, true, (12043/40000)⟩, ⟨359, true, (189269/500000)⟩, ⟨349, true, (107271/250000)⟩, ⟨237, true, (327369/1000000)⟩, ⟨235, true, (24249/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [36, 94, 13], ⟨156, true, (86637/250000)⟩⟩, ⟨.polynomial 96, [30, 94, 92], ⟨589, true, (89603/250000)⟩⟩, ⟨.polynomial 4, [118, 13, 54, 63, 92], ⟨28, true, (131613/1000000)⟩⟩, ⟨.polynomial 6, [14, 115, 58, 50, 89], ⟨15, true, (132467/1000000)⟩⟩, ⟨.polynomial 10, [66, 7, 107, 13, 44], ⟨358, true, (145539/1000000)⟩⟩, ⟨.polynomial 74, [108, 7, 10, 8, 45], ⟨389, true, (57927/250000)⟩⟩, ⟨.polynomial 76, [48, 105, 52, 109, 44], ⟨248, true, (40927/250000)⟩⟩, ⟨.polynomial 97, [19, 106, 58, 2, 94], ⟨345, true, (25869/200000)⟩⟩]
def state48 : List Endpoint := [⟨345, true, (25869/200000)⟩, ⟨248, true, (40927/250000)⟩, ⟨389, true, (57927/250000)⟩, ⟨358, true, (145539/1000000)⟩, ⟨15, true, (132467/1000000)⟩, ⟨28, true, (131613/1000000)⟩, ⟨589, true, (89603/250000)⟩, ⟨156, true, (86637/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨345, true, (25869/200000)⟩, ⟨248, true, (40927/250000)⟩, ⟨389, true, (57927/250000)⟩, ⟨358, true, (145539/1000000)⟩, ⟨15, true, (132467/1000000)⟩, ⟨28, true, (131613/1000000)⟩, ⟨589, true, (89603/250000)⟩, ⟨156, true, (86637/250000)⟩, ⟨489, true, (166519/500000)⟩, ⟨149, true, (316953/1000000)⟩, ⟨139, true, (19877/50000)⟩, ⟨138, true, (12043/40000)⟩, ⟨359, true, (189269/500000)⟩, ⟨237, true, (327369/1000000)⟩, ⟨235, true, (24249/62500)⟩, ⟨48, true, (10711/31250)⟩, ⟨135, true, (705729/1000000)⟩, ⟨249, true, (176947/250000)⟩, ⟨58, true, (149267/200000)⟩, ⟨35, true, (705729/1000000)⟩, ⟨167, true, (156337/1000000)⟩, ⟨367, true, (105879/1000000)⟩, ⟨378, true, (30777/200000)⟩, ⟨78, true, (26551/62500)⟩, ⟨456, false, (327107/1000000)⟩, ⟨469, true, (364403/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (12849/100000)⟩, ⟨78, false, (611083/1000000)⟩, ⟨689, false, (397499/1000000)⟩, ⟨56, false, (532819/1000000)⟩, ⟨178, false, (236479/500000)⟩, ⟨478, true, (73519/500000)⟩, ⟨357, true, (18881/125000)⟩, ⟨179, true, (130953/1000000)⟩, ⟨468, true, (9797/62500)⟩, ⟨568, true, (62669/250000)⟩, ⟨169, true, (10577/50000)⟩, ⟨135, false, (871351/1000000)⟩, ⟨134, false, (717097/1000000)⟩, ⟨146, true, (201477/1000000)⟩, ⟨245, true, (341607/1000000)⟩, ⟨18, true, (331949/1000000)⟩, ⟨568, false, (217729/500000)⟩, ⟨56, true, (348037/1000000)⟩, ⟨49, true, (80493/200000)⟩, ⟨25, true, (6654/15625)⟩, ⟨14, true, (201259/1000000)⟩, ⟨356, true, (83247/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 45, 47, 48, 49, 54, 55, 56, 57, 58, 60, 64, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 77, [4, 33, 87, 16, 64], ⟨157, true, (97709/1000000)⟩⟩, ⟨.polynomial 78, [20, 69, 88, 49, 31], ⟨357, true, (1903/12500)⟩⟩, ⟨.polynomial 79, [89, 38, 20, 70, 32], ⟨578, true, (174021/1000000)⟩⟩, ⟨.polynomial 81, [47, 29, 88, 51, 46], ⟨36, true, (12753/100000)⟩⟩, ⟨.polynomial 82, [48, 70, 89, 11, 47], ⟨16, true, (148341/1000000)⟩⟩, ⟨.polynomial 105, [87, 12, 86, 45, 29], ⟨126, true, (155809/1000000)⟩⟩, ⟨.polynomial 83, [11, 9, 24, 90, 63], ⟨38, true, (21699/200000)⟩⟩, ⟨.polynomial 85, [76, 3, 17, 51, 19, 2, 45], ⟨69, true, (5921/25000)⟩⟩]
def state49 : List Endpoint := [⟨69, true, (5921/25000)⟩, ⟨38, true, (21699/200000)⟩, ⟨126, true, (155809/1000000)⟩, ⟨16, true, (148341/1000000)⟩, ⟨36, true, (12753/100000)⟩, ⟨578, true, (174021/1000000)⟩, ⟨357, true, (1903/12500)⟩, ⟨157, true, (97709/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 86, [76, 1, 29, 26, 6, 93, 36], ⟨356, true, (84497/500000)⟩⟩, ⟨.polynomial 87, [10, 84, 17, 36, 26, 35, 64], ⟨346, true, (159117/1000000)⟩⟩, ⟨.polynomial 27, [56, 82, 90, 57, 97, 93, 63], ⟨27, true, (48459/200000)⟩⟩, ⟨.polynomial 28, [55, 83, 79, 58, 98, 51, 64], ⟨67, true, (20659/125000)⟩⟩, ⟨.polynomial 29, [16, 44, 54, 86, 30, 84, 63], ⟨47, true, (71581/500000)⟩⟩, ⟨.polynomial 89, [103, 49, 27, 98, 59, 39, 77], ⟨268, true, (4947/40000)⟩⟩, ⟨.polynomial 100, [23, 99, 100, 49, 59, 80, 43], ⟨14, true, (204991/1000000)⟩⟩, ⟨.polynomial 90, [86, 90, 26, 40, 92, 52, 54], ⟨689, true, (43313/200000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (43313/200000)⟩, ⟨14, true, (204991/1000000)⟩, ⟨268, true, (4947/40000)⟩, ⟨47, true, (71581/500000)⟩, ⟨67, true, (20659/125000)⟩, ⟨27, true, (48459/200000)⟩, ⟨346, true, (159117/1000000)⟩, ⟨356, true, (84497/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 103, [20, 81, 85, 39, 102, 13, 47], ⟨59, true, (143799/1000000)⟩⟩, ⟨.polynomial 91, [21, 82, 59, 84, 35, 51, 68], ⟨79, true, (168467/1000000)⟩⟩, ⟨.polynomial 33, [34, 83, 29, 85, 21, 52, 69], ⟨379, true, (26943/200000)⟩⟩, ⟨.polynomial 101, [60, 3, 100, 27, 101, 25, 74], ⟨456, true, (15777/100000)⟩⟩, ⟨.polynomial 34, [9, 107, 100], ⟨25, true, (85659/200000)⟩⟩, ⟨.polynomial 92, [17, 9, 42], ⟨37, true, (398681/1000000)⟩⟩, ⟨.polynomial 35, [9, 109, 96], ⟨45, true, (164581/500000)⟩⟩, ⟨.polynomial 93, [10, 5, 93], ⟨49, true, (404629/1000000)⟩⟩]
def state51 : List Endpoint := [⟨49, true, (404629/1000000)⟩, ⟨45, true, (164581/500000)⟩, ⟨37, true, (398681/1000000)⟩, ⟨25, true, (85659/200000)⟩, ⟨456, true, (15777/100000)⟩, ⟨379, true, (26943/200000)⟩, ⟨79, true, (168467/1000000)⟩, ⟨59, true, (143799/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨49, true, (404629/1000000)⟩, ⟨45, true, (164581/500000)⟩, ⟨37, true, (398681/1000000)⟩, ⟨25, true, (85659/200000)⟩, ⟨456, true, (15777/100000)⟩, ⟨379, true, (26943/200000)⟩, ⟨59, true, (143799/1000000)⟩, ⟨14, true, (204991/1000000)⟩, ⟨268, true, (4947/40000)⟩, ⟨47, true, (71581/500000)⟩, ⟨67, true, (20659/125000)⟩, ⟨346, true, (159117/1000000)⟩, ⟨356, true, (84497/500000)⟩, ⟨69, true, (5921/25000)⟩, ⟨38, true, (21699/200000)⟩, ⟨126, true, (155809/1000000)⟩, ⟨16, true, (148341/1000000)⟩, ⟨36, true, (12753/100000)⟩, ⟨578, true, (174021/1000000)⟩, ⟨357, true, (1903/12500)⟩, ⟨157, true, (97709/1000000)⟩, ⟨345, true, (25869/200000)⟩, ⟨389, true, (57927/250000)⟩, ⟨358, true, (145539/1000000)⟩, ⟨15, true, (132467/1000000)⟩, ⟨489, true, (166519/500000)⟩, ⟨149, true, (316953/1000000)⟩, ⟨139, true, (19877/50000)⟩, ⟨138, true, (12043/40000)⟩, ⟨237, true, (327369/1000000)⟩, ⟨48, true, (10711/31250)⟩, ⟨135, true, (705729/1000000)⟩, ⟨249, true, (176947/250000)⟩, ⟨58, true, (149267/200000)⟩, ⟨35, true, (705729/1000000)⟩, ⟨167, true, (156337/1000000)⟩, ⟨367, true, (105879/1000000)⟩, ⟨378, true, (30777/200000)⟩, ⟨78, true, (26551/62500)⟩, ⟨236, true, (12849/100000)⟩, ⟨56, false, (532819/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [79, 10, 60], ⟨56, true, (43909/125000)⟩⟩, ⟨.polynomial 104, [0, 54, 78], ⟨568, false, (432223/1000000)⟩⟩, ⟨.polynomial 37, [18, 79, 60], ⟨18, true, (334341/1000000)⟩⟩, ⟨.polynomial 39, [42, 76, 15], ⟨235, true, (97621/250000)⟩⟩, ⟨.polynomial 102, [78, 77, 8], ⟨245, true, (34377/100000)⟩⟩, ⟨.polynomial 95, [71, 69, 25], ⟨145, true, (283709/1000000)⟩⟩, ⟨.polynomial 46, [26, 66, 41], ⟨156, true, (173523/500000)⟩⟩, ⟨.polynomial 47, [25, 66, 64], ⟨589, true, (360021/1000000)⟩⟩]
def state52 : List Endpoint := [⟨589, true, (360021/1000000)⟩, ⟨156, true, (173523/500000)⟩, ⟨145, true, (283709/1000000)⟩, ⟨245, true, (34377/100000)⟩, ⟨235, true, (97621/250000)⟩, ⟨18, true, (334341/1000000)⟩, ⟨568, false, (432223/1000000)⟩, ⟨56, true, (43909/125000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [4, 59], ⟨234, true, (89411/500000)⟩⟩, ⟨.polynomial 50, [2, 54], ⟨146, true, (203727/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (716291/1000000)⟩⟩, ⟨.polynomial 52, [32], ⟨135, false, (174131/200000)⟩⟩, ⟨.polynomial 52, [43], ⟨345, false, (294271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 25, 12, 30, 91, 40, 74], ⟨169, true, (4301/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 33, 93, 16, 38, 45], ⟨157, true, (97889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [56, 51, 25, 32, 48, 38, 33], ⟨568, true, (63167/250000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (63167/250000)⟩, ⟨157, true, (97889/1000000)⟩, ⟨169, true, (4301/20000)⟩, ⟨345, false, (294271/1000000)⟩, ⟨135, false, (174131/200000)⟩, ⟨134, false, (716291/1000000)⟩, ⟨146, true, (203727/1000000)⟩, ⟨234, true, (89411/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 83, 29, 33, 46, 85, 41], ⟨468, true, (157899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [72, 84, 30, 34, 55, 54, 74], ⟨678, true, (7379/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 84, 97, 27, 96, 44, 79], ⟨179, true, (130979/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [59, 79, 29, 98, 53, 31], ⟨357, true, (152677/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 80, 30, 99, 50, 85, 3], ⟨478, true, (1849/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [61, 81, 31, 100, 54, 5], ⟨578, true, (174369/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [62, 82, 32, 101, 19, 65, 80], ⟨178, false, (46991/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 7, 100, 22, 76], ⟨56, false, (530827/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, false, (530827/1000000)⟩, ⟨178, false, (46991/100000)⟩, ⟨578, true, (174369/1000000)⟩, ⟨478, true, (1849/12500)⟩, ⟨357, true, (152677/1000000)⟩, ⟨179, true, (130979/1000000)⟩, ⟨678, true, (7379/50000)⟩, ⟨468, true, (157899/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 8, 101, 23, 76, 16], ⟨689, false, (394023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 3, 63, 104, 78], ⟨78, false, (304563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 103, 36, 108, 55, 102], ⟨236, true, (64391/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 17, 42, 101, 103, 96, 55], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 86, 36, 43, 60, 54, 53], ⟨469, true, (364883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 22, 97, 41, 17], ⟨156, false, (608661/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [76, 88, 2, 98, 35, 11, 87], ⟨679, true, (53991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 16, 95, 97, 61, 64, 28], ⟨78, true, (53373/125000)⟩⟩]
def state55 : List Endpoint := [⟨78, true, (53373/125000)⟩, ⟨679, true, (53991/500000)⟩, ⟨156, false, (608661/1000000)⟩, ⟨469, true, (364883/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (64391/500000)⟩, ⟨78, false, (304563/500000)⟩, ⟨689, false, (394023/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨78, true, (53373/125000)⟩, ⟨679, true, (53991/500000)⟩, ⟨156, false, (608661/1000000)⟩, ⟨469, true, (364883/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (64391/500000)⟩, ⟨78, false, (304563/500000)⟩, ⟨689, false, (394023/1000000)⟩, ⟨56, false, (530827/1000000)⟩, ⟨178, false, (46991/100000)⟩, ⟨578, true, (174369/1000000)⟩, ⟨478, true, (1849/12500)⟩, ⟨357, true, (152677/1000000)⟩, ⟨179, true, (130979/1000000)⟩, ⟨678, true, (7379/50000)⟩, ⟨468, true, (157899/1000000)⟩, ⟨568, true, (63167/250000)⟩, ⟨157, true, (97889/1000000)⟩, ⟨169, true, (4301/20000)⟩, ⟨345, false, (294271/1000000)⟩, ⟨135, false, (174131/200000)⟩, ⟨134, false, (716291/1000000)⟩, ⟨146, true, (203727/1000000)⟩, ⟨234, true, (89411/500000)⟩, ⟨156, true, (173523/500000)⟩, ⟨245, true, (34377/100000)⟩, ⟨18, true, (334341/1000000)⟩, ⟨568, false, (432223/1000000)⟩, ⟨56, true, (43909/125000)⟩, ⟨49, true, (404629/1000000)⟩, ⟨45, true, (164581/500000)⟩, ⟨25, true, (85659/200000)⟩, ⟨379, true, (26943/200000)⟩, ⟨59, true, (143799/1000000)⟩, ⟨14, true, (204991/1000000)⟩, ⟨346, true, (159117/1000000)⟩, ⟨356, true, (84497/500000)⟩, ⟨38, true, (21699/200000)⟩, ⟨345, true, (25869/200000)⟩, ⟨389, true, (57927/250000)⟩, ⟨138, true, (12043/40000)⟩, ⟨167, true, (156337/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (139870906188757/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 31, 32, 33, 35, 37, 38, 39, 43, 44, 46, 53, 54, 60, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [45, 13, 62, 64, 69, 40, 39], ⟨378, true, (7713/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 42, 61, 18, 39, 71, 36], ⟨347, true, (202613/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 59, 61, 12, 38, 6, 69], ⟨367, true, (13277/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [46, 60, 62, 13, 27, 61, 21], ⟨167, true, (39519/250000)⟩⟩, ⟨.polynomial 53, [1, 64], ⟨35, true, (353033/500000)⟩⟩, ⟨.polynomial 54, [65, 19], ⟨58, true, (74743/100000)⟩⟩, ⟨.polynomial 55, [77, 7], ⟨249, true, (88479/125000)⟩⟩, ⟨.polynomial 56, [4, 67], ⟨135, true, (353033/500000)⟩⟩]
def state56 : List Endpoint := [⟨135, true, (353033/500000)⟩, ⟨249, true, (88479/125000)⟩, ⟨58, true, (74743/100000)⟩, ⟨35, true, (353033/500000)⟩, ⟨167, true, (39519/250000)⟩, ⟨367, true, (13277/125000)⟩, ⟨347, true, (202613/1000000)⟩, ⟨378, true, (7713/50000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [88, 85, 23], ⟨48, true, (343899/1000000)⟩⟩, ⟨.polynomial 62, [14, 80, 6], ⟨237, true, (163999/500000)⟩⟩, ⟨.polynomial 65, [8, 42, 72], ⟨349, true, (53791/125000)⟩⟩, ⟨.polynomial 66, [23, 43, 70], ⟨359, true, (47549/125000)⟩⟩, ⟨.polynomial 67, [80, 16, 70], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 68, [81, 80, 31], ⟨139, true, (8021/20000)⟩⟩, ⟨.polynomial 69, [78, 76, 27], ⟨149, true, (316979/1000000)⟩⟩, ⟨.polynomial 70, [26, 77, 72], ⟨489, true, (2087/6250)⟩⟩]
def state57 : List Endpoint := [⟨489, true, (2087/6250)⟩, ⟨149, true, (316979/1000000)⟩, ⟨139, true, (8021/20000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (47549/125000)⟩, ⟨349, true, (53791/125000)⟩, ⟨237, true, (163999/500000)⟩, ⟨48, true, (343899/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 71, [33, 76, 12], ⟨156, true, (69793/200000)⟩⟩, ⟨.polynomial 96, [27, 76, 74], ⟨589, true, (360369/1000000)⟩⟩, ⟨.polynomial 4, [100, 12, 49, 55, 74], ⟨28, true, (132321/1000000)⟩⟩, ⟨.polynomial 6, [13, 97, 52, 45, 71], ⟨15, true, (67079/500000)⟩⟩, ⟨.polynomial 10, [58, 7, 89, 12, 41], ⟨358, true, (146039/1000000)⟩⟩, ⟨.polynomial 74, [90, 7, 10, 8, 42], ⟨389, true, (232949/1000000)⟩⟩, ⟨.polynomial 76, [45, 87, 47, 91, 41], ⟨248, true, (165157/1000000)⟩⟩, ⟨.polynomial 97, [18, 88, 53, 2, 76], ⟨345, true, (811/6250)⟩⟩]
def state58 : List Endpoint := [⟨345, true, (811/6250)⟩, ⟨248, true, (165157/1000000)⟩, ⟨389, true, (232949/1000000)⟩, ⟨358, true, (146039/1000000)⟩, ⟨15, true, (67079/500000)⟩, ⟨28, true, (132321/1000000)⟩, ⟨589, true, (360369/1000000)⟩, ⟨156, true, (69793/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [4, 36, 103, 16, 80], ⟨157, true, (19657/200000)⟩⟩, ⟨.polynomial 78, [20, 85, 104, 61, 33], ⟨357, true, (153309/1000000)⟩⟩, ⟨.polynomial 79, [105, 42, 20, 86, 34], ⟨578, true, (35043/200000)⟩⟩, ⟨.polynomial 81, [55, 31, 104, 63, 54], ⟨36, true, (64943/500000)⟩⟩, ⟨.polynomial 82, [56, 86, 105, 11, 55], ⟨16, true, (150667/1000000)⟩⟩, ⟨.polynomial 83, [10, 8, 23, 105, 79], ⟨38, true, (108827/1000000)⟩⟩, ⟨.polynomial 85, [91, 2, 16, 58, 18, 1, 50], ⟨69, true, (241507/1000000)⟩⟩, ⟨.polynomial 86, [91, 1, 28, 25, 5, 108, 37], ⟨356, true, (34071/200000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (34071/200000)⟩, ⟨69, true, (241507/1000000)⟩, ⟨38, true, (108827/1000000)⟩, ⟨16, true, (150667/1000000)⟩, ⟨36, true, (64943/500000)⟩, ⟨578, true, (35043/200000)⟩, ⟨357, true, (153309/1000000)⟩, ⟨157, true, (19657/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 87, [9, 99, 16, 37, 25, 36, 80], ⟨346, true, (159519/1000000)⟩⟩, ⟨.polynomial 27, [64, 97, 105, 67, 112, 108, 79], ⟨27, true, (243653/1000000)⟩⟩, ⟨.polynomial 28, [62, 98, 94, 68, 113, 56, 80], ⟨67, true, (167301/1000000)⟩⟩, ⟨.polynomial 29, [15, 46, 61, 101, 29, 99, 79], ⟨47, true, (143989/1000000)⟩⟩, ⟨.polynomial 100, [21, 113, 114, 51, 65, 94, 43], ⟨14, true, (207587/1000000)⟩⟩, ⟨.polynomial 90, [100, 104, 24, 40, 106, 55, 58], ⟨689, true, (217467/1000000)⟩⟩, ⟨.polynomial 103, [18, 95, 99, 38, 116, 11, 47], ⟨59, true, (36433/250000)⟩⟩, ⟨.polynomial 91, [19, 96, 65, 98, 33, 52, 83], ⟨79, true, (33823/200000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (33823/200000)⟩, ⟨59, true, (36433/250000)⟩, ⟨689, true, (217467/1000000)⟩, ⟨14, true, (207587/1000000)⟩, ⟨47, true, (143989/1000000)⟩, ⟨67, true, (167301/1000000)⟩, ⟨27, true, (243653/1000000)⟩, ⟨346, true, (159519/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨79, true, (33823/200000)⟩, ⟨59, true, (36433/250000)⟩, ⟨689, true, (217467/1000000)⟩, ⟨14, true, (207587/1000000)⟩, ⟨47, true, (143989/1000000)⟩, ⟨67, true, (167301/1000000)⟩, ⟨27, true, (243653/1000000)⟩, ⟨346, true, (159519/1000000)⟩, ⟨356, true, (34071/200000)⟩, ⟨69, true, (241507/1000000)⟩, ⟨38, true, (108827/1000000)⟩, ⟨16, true, (150667/1000000)⟩, ⟨36, true, (64943/500000)⟩, ⟨578, true, (35043/200000)⟩, ⟨357, true, (153309/1000000)⟩, ⟨157, true, (19657/200000)⟩, ⟨345, true, (811/6250)⟩, ⟨389, true, (232949/1000000)⟩, ⟨358, true, (146039/1000000)⟩, ⟨15, true, (67079/500000)⟩, ⟨589, true, (360369/1000000)⟩, ⟨489, true, (2087/6250)⟩, ⟨149, true, (316979/1000000)⟩, ⟨139, true, (8021/20000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨237, true, (163999/500000)⟩, ⟨48, true, (343899/1000000)⟩, ⟨135, true, (353033/500000)⟩, ⟨58, true, (74743/100000)⟩, ⟨35, true, (353033/500000)⟩, ⟨167, true, (39519/250000)⟩, ⟨367, true, (13277/125000)⟩, ⟨378, true, (7713/50000)⟩, ⟨78, true, (53373/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (64391/500000)⟩, ⟨56, false, (530827/1000000)⟩, ⟨179, true, (130979/1000000)⟩, ⟨245, true, (34377/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨245, false, (13974021919408271/25200400000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 37, 39, 40, 44, 45, 48, 53, 65, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 33, [27, 54, 24, 56, 18, 37, 41], ⟨379, true, (26967/200000)⟩⟩, ⟨.polynomial 101, [39, 3, 70, 22, 71, 21, 46], ⟨456, true, (1987/12500)⟩⟩, ⟨.polynomial 34, [8, 77, 70], ⟨25, true, (429653/1000000)⟩⟩, ⟨.polynomial 92, [15, 8, 34], ⟨37, true, (403403/1000000)⟩⟩, ⟨.polynomial 35, [8, 79, 66], ⟨45, true, (329989/1000000)⟩⟩, ⟨.polynomial 93, [9, 5, 64], ⟨49, true, (50763/125000)⟩⟩, ⟨.polynomial 36, [81, 11, 63], ⟨56, true, (353301/1000000)⟩⟩, ⟨.polynomial 104, [0, 57, 80], ⟨568, false, (215097/500000)⟩⟩]
def state61 : List Endpoint := [⟨568, false, (215097/500000)⟩, ⟨56, true, (353301/1000000)⟩, ⟨49, true, (50763/125000)⟩, ⟨45, true, (329989/1000000)⟩, ⟨37, true, (403403/1000000)⟩, ⟨25, true, (429653/1000000)⟩, ⟨456, true, (1987/12500)⟩, ⟨379, true, (26967/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 37, [19, 81, 63], ⟨18, true, (336667/1000000)⟩⟩, ⟨.polynomial 39, [44, 78, 17], ⟨235, true, (392137/1000000)⟩⟩, ⟨.polynomial 102, [80, 79, 8], ⟨245, true, (1078/3125)⟩⟩, ⟨.polynomial 95, [73, 71, 26], ⟨145, true, (56857/200000)⟩⟩, ⟨.polynomial 46, [27, 69, 42], ⟨156, true, (349361/1000000)⟩⟩, ⟨.polynomial 47, [26, 69, 67], ⟨589, true, (72243/200000)⟩⟩, ⟨.polynomial 49, [4, 62], ⟨234, true, (179579/1000000)⟩⟩, ⟨.polynomial 50, [2, 58], ⟨146, true, (102543/500000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (102543/500000)⟩, ⟨234, true, (179579/1000000)⟩, ⟨589, true, (72243/200000)⟩, ⟨156, true, (349361/1000000)⟩, ⟨145, true, (56857/200000)⟩, ⟨245, true, (1078/3125)⟩, ⟨235, true, (392137/1000000)⟩, ⟨18, true, (336667/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 51, [4], ⟨134, false, (143143/200000)⟩⟩, ⟨.polynomial 52, [33], ⟨135, false, (5439/6250)⟩⟩, ⟨.polynomial 52, [45], ⟨345, false, (146967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 27, 12, 31, 93, 42, 77], ⟨169, true, (21717/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 34, 95, 16, 39, 47], ⟨157, true, (49191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [60, 52, 26, 33, 49, 39, 34], ⟨568, true, (126921/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 85, 31, 34, 48, 87, 43], ⟨468, true, (158847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 86, 32, 35, 56, 55, 77], ⟨678, true, (5931/40000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (5931/40000)⟩, ⟨468, true, (158847/1000000)⟩, ⟨568, true, (126921/500000)⟩, ⟨157, true, (49191/500000)⟩, ⟨169, true, (21717/100000)⟩, ⟨345, false, (146967/500000)⟩, ⟨135, false, (5439/6250)⟩, ⟨134, false, (143143/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 86, 99, 28, 98, 46, 82], ⟨179, true, (130983/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 82, 30, 100, 54, 33], ⟨357, true, (153547/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 83, 31, 101, 52, 87, 3], ⟨478, true, (148493/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [63, 84, 32, 102, 55, 5], ⟨578, true, (175421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [64, 85, 33, 103, 19, 69, 83], ⟨178, false, (468127/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 7, 102, 22, 79], ⟨56, false, (529653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [80, 8, 103, 23, 79, 16], ⟨689, false, (391867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 3, 64, 106, 81], ⟨78, false, (304037/500000)⟩⟩]
def state64 : List Endpoint := [⟨78, false, (304037/500000)⟩, ⟨689, false, (391867/1000000)⟩, ⟨56, false, (529653/1000000)⟩, ⟨178, false, (468127/1000000)⟩, ⟨578, true, (175421/1000000)⟩, ⟨478, true, (148493/1000000)⟩, ⟨357, true, (153547/1000000)⟩, ⟨179, true, (130983/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 105, 37, 110, 57, 104], ⟨236, true, (128941/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [15, 20, 97, 41, 15], ⟨156, false, (121377/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [78, 89, 68, 98, 33, 9, 88], ⟨679, true, (108003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [78, 14, 95, 97, 61, 63, 26], ⟨78, true, (214387/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [78, 11, 95, 96, 101, 60, 53], ⟨378, true, (1931/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 67, 94, 16, 53, 103, 44], ⟨347, true, (203201/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 92, 94, 10, 46, 72, 101], ⟨367, true, (133/1250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [79, 93, 95, 11, 26, 94, 19], ⟨167, true, (159113/1000000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (159113/1000000)⟩, ⟨367, true, (133/1250)⟩, ⟨347, true, (203201/1000000)⟩, ⟨378, true, (1931/12500)⟩, ⟨78, true, (214387/500000)⟩, ⟨679, true, (108003/1000000)⟩, ⟨156, false, (121377/200000)⟩, ⟨236, true, (128941/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨167, true, (159113/1000000)⟩, ⟨367, true, (133/1250)⟩, ⟨347, true, (203201/1000000)⟩, ⟨378, true, (1931/12500)⟩, ⟨78, true, (214387/500000)⟩, ⟨679, true, (108003/1000000)⟩, ⟨236, true, (128941/1000000)⟩, ⟨78, false, (304037/500000)⟩, ⟨689, false, (391867/1000000)⟩, ⟨56, false, (529653/1000000)⟩, ⟨178, false, (468127/1000000)⟩, ⟨478, true, (148493/1000000)⟩, ⟨357, true, (153547/1000000)⟩, ⟨179, true, (130983/1000000)⟩, ⟨678, true, (5931/40000)⟩, ⟨468, true, (158847/1000000)⟩, ⟨568, true, (126921/500000)⟩, ⟨157, true, (49191/500000)⟩, ⟨169, true, (21717/100000)⟩, ⟨345, false, (146967/500000)⟩, ⟨135, false, (5439/6250)⟩, ⟨134, false, (143143/200000)⟩, ⟨146, true, (102543/500000)⟩, ⟨234, true, (179579/1000000)⟩, ⟨245, true, (1078/3125)⟩, ⟨18, true, (336667/1000000)⟩, ⟨568, false, (215097/500000)⟩, ⟨56, true, (353301/1000000)⟩, ⟨49, true, (50763/125000)⟩, ⟨45, true, (329989/1000000)⟩, ⟨25, true, (429653/1000000)⟩, ⟨379, true, (26967/200000)⟩, ⟨59, true, (36433/250000)⟩, ⟨14, true, (207587/1000000)⟩, ⟨356, true, (34071/200000)⟩, ⟨38, true, (108827/1000000)⟩, ⟨345, true, (811/6250)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 34, 35, 37, 39, 41, 43, 48, 50, 56, 64, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [1, 56], ⟨35, true, (113/160)⟩⟩, ⟨.polynomial 54, [57, 15], ⟨58, true, (1197/1600)⟩⟩, ⟨.polynomial 55, [68, 7], ⟨249, true, (707853/1000000)⟩⟩, ⟨.polynomial 56, [4, 59], ⟨135, true, (113/160)⟩⟩, ⟨.polynomial 57, [79, 76, 19], ⟨48, true, (344847/1000000)⟩⟩, ⟨.polynomial 62, [11, 71, 6], ⟨237, true, (328341/1000000)⟩⟩, ⟨.polynomial 65, [8, 37, 64], ⟨349, true, (107759/250000)⟩⟩, ⟨.polynomial 66, [19, 38, 62], ⟨359, true, (190691/500000)⟩⟩]
def state66 : List Endpoint := [⟨359, true, (190691/500000)⟩, ⟨349, true, (107759/250000)⟩, ⟨237, true, (328341/1000000)⟩, ⟨48, true, (344847/1000000)⟩, ⟨135, true, (113/160)⟩, ⟨249, true, (707853/1000000)⟩, ⟨58, true, (1197/1600)⟩, ⟨35, true, (113/160)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [71, 70, 26], ⟨139, true, (40317/100000)⟩⟩, ⟨.polynomial 69, [68, 67, 22], ⟨149, true, (316983/1000000)⟩⟩, ⟨.polynomial 70, [21, 68, 63], ⟨489, true, (334493/1000000)⟩⟩, ⟨.polynomial 71, [28, 67, 11], ⟨156, true, (70099/200000)⟩⟩, ⟨.polynomial 4, [89, 10, 42, 47, 64], ⟨28, true, (5309/40000)⟩⟩, ⟨.polynomial 6, [11, 86, 45, 38, 61], ⟨15, true, (33839/250000)⟩⟩, ⟨.polynomial 10, [50, 51, 78, 10, 35], ⟨358, true, (29271/200000)⟩⟩, ⟨.polynomial 74, [79, 6, 8, 52, 36], ⟨389, true, (23371/100000)⟩⟩]
def state67 : List Endpoint := [⟨389, true, (23371/100000)⟩, ⟨358, true, (29271/200000)⟩, ⟨15, true, (33839/250000)⟩, ⟨28, true, (5309/40000)⟩, ⟨156, true, (70099/200000)⟩, ⟨489, true, (334493/1000000)⟩, ⟨149, true, (316983/1000000)⟩, ⟨139, true, (40317/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [39, 76, 40, 80, 35], ⟨248, true, (82981/500000)⟩⟩, ⟨.polynomial 97, [16, 77, 46, 2, 66], ⟨345, true, (130037/1000000)⟩⟩, ⟨.polynomial 77, [4, 30, 92, 14, 70], ⟨157, true, (12331/125000)⟩⟩, ⟨.polynomial 78, [18, 75, 93, 53, 28], ⟨357, true, (481/3125)⟩⟩, ⟨.polynomial 79, [94, 36, 18, 76, 29], ⟨578, true, (43983/250000)⟩⟩, ⟨.polynomial 81, [48, 59, 93, 55, 47], ⟨36, true, (26267/200000)⟩⟩, ⟨.polynomial 82, [49, 76, 94, 10, 48], ⟨16, true, (152147/1000000)⟩⟩, ⟨.polynomial 83, [10, 8, 21, 94, 70], ⟨38, true, (10903/100000)⟩⟩]
def state68 : List Endpoint := [⟨38, true, (10903/100000)⟩, ⟨16, true, (152147/1000000)⟩, ⟨36, true, (26267/200000)⟩, ⟨578, true, (43983/250000)⟩, ⟨357, true, (481/3125)⟩, ⟨157, true, (12331/125000)⟩, ⟨345, true, (130037/1000000)⟩, ⟨248, true, (82981/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 85, [81, 2, 15, 51, 16, 1, 44], ⟨69, true, (244393/1000000)⟩⟩, ⟨.polynomial 86, [81, 1, 26, 23, 5, 97, 32], ⟨356, true, (85561/500000)⟩⟩, ⟨.polynomial 87, [9, 88, 15, 32, 23, 64, 71], ⟨346, true, (19969/125000)⟩⟩, ⟨.polynomial 27, [57, 86, 94, 60, 101, 97, 70], ⟨27, true, (61131/250000)⟩⟩, ⟨.polynomial 28, [55, 87, 84, 61, 102, 50, 71], ⟨67, true, (84309/500000)⟩⟩, ⟨.polynomial 29, [15, 40, 54, 90, 27, 88, 70], ⟨47, true, (144629/1000000)⟩⟩, ⟨.polynomial 100, [20, 102, 103, 45, 58, 84, 38], ⟨14, true, (41861/200000)⟩⟩, ⟨.polynomial 103, [17, 84, 88, 35, 104, 10, 41], ⟨59, true, (147023/1000000)⟩⟩]
def state69 : List Endpoint := [⟨59, true, (147023/1000000)⟩, ⟨14, true, (41861/200000)⟩, ⟨47, true, (144629/1000000)⟩, ⟨67, true, (84309/500000)⟩, ⟨27, true, (61131/250000)⟩, ⟨346, true, (19969/125000)⟩, ⟨356, true, (85561/500000)⟩, ⟨69, true, (244393/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨59, true, (147023/1000000)⟩, ⟨14, true, (41861/200000)⟩, ⟨47, true, (144629/1000000)⟩, ⟨67, true, (84309/500000)⟩, ⟨27, true, (61131/250000)⟩, ⟨346, true, (19969/125000)⟩, ⟨356, true, (85561/500000)⟩, ⟨69, true, (244393/1000000)⟩, ⟨38, true, (10903/100000)⟩, ⟨16, true, (152147/1000000)⟩, ⟨36, true, (26267/200000)⟩, ⟨578, true, (43983/250000)⟩, ⟨357, true, (481/3125)⟩, ⟨157, true, (12331/125000)⟩, ⟨345, true, (130037/1000000)⟩, ⟨389, true, (23371/100000)⟩, ⟨358, true, (29271/200000)⟩, ⟨15, true, (33839/250000)⟩, ⟨489, true, (334493/1000000)⟩, ⟨149, true, (316983/1000000)⟩, ⟨139, true, (40317/100000)⟩, ⟨237, true, (328341/1000000)⟩, ⟨48, true, (344847/1000000)⟩, ⟨135, true, (113/160)⟩, ⟨58, true, (1197/1600)⟩, ⟨35, true, (113/160)⟩, ⟨167, true, (159113/1000000)⟩, ⟨367, true, (133/1250)⟩, ⟨378, true, (1931/12500)⟩, ⟨78, true, (214387/500000)⟩, ⟨56, false, (529653/1000000)⟩, ⟨179, true, (130983/1000000)⟩, ⟨18, true, (336667/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (55058868553021/100400000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (57984372286893/100400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33, 35, 36, 41, 45, 57, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 91, [17, 48, 32, 50, 24, 31, 37], ⟨79, true, (169619/1000000)⟩⟩, ⟨.polynomial 33, [24, 49, 34, 51, 17, 32, 38], ⟨379, true, (67453/500000)⟩⟩, ⟨.polynomial 34, [6, 71, 64], ⟨25, true, (107631/250000)⟩⟩, ⟨.polynomial 92, [13, 6, 30], ⟨37, true, (406353/1000000)⟩⟩, ⟨.polynomial 35, [6, 73, 60], ⟨45, true, (330629/1000000)⟩⟩, ⟨.polynomial 93, [7, 4, 58], ⟨49, true, (25453/62500)⟩⟩, ⟨.polynomial 36, [75, 9, 57], ⟨56, true, (177309/500000)⟩⟩, ⟨.polynomial 104, [0, 51, 74], ⟨568, false, (428877/1000000)⟩⟩]
def state70 : List Endpoint := [⟨568, false, (428877/1000000)⟩, ⟨56, true, (177309/500000)⟩, ⟨49, true, (25453/62500)⟩, ⟨45, true, (330629/1000000)⟩, ⟨37, true, (406353/1000000)⟩, ⟨25, true, (107631/250000)⟩, ⟨379, true, (67453/500000)⟩, ⟨79, true, (169619/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 37, [17, 75, 57], ⟨18, true, (338147/1000000)⟩⟩, ⟨.polynomial 95, [65, 63, 22], ⟨145, true, (35581/125000)⟩⟩, ⟨.polynomial 46, [23, 61, 36], ⟨156, true, (350761/1000000)⟩⟩, ⟨.polynomial 47, [22, 61, 59], ⟨589, true, (90483/250000)⟩⟩, ⟨.polynomial 50, [1, 51], ⟨146, true, (205907/1000000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (89419/125000)⟩⟩, ⟨.polynomial 52, [28], ⟨135, false, (869963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 21, 8, 25, 83, 35, 67], ⟨169, true, (21849/100000)⟩⟩]
def state71 : List Endpoint := [⟨169, true, (21849/100000)⟩, ⟨135, false, (869963/1000000)⟩, ⟨134, false, (89419/125000)⟩, ⟨146, true, (205907/1000000)⟩, ⟨589, true, (90483/250000)⟩, ⟨156, true, (350761/1000000)⟩, ⟨145, true, (35581/125000)⟩, ⟨18, true, (338147/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [63, 28, 85, 12, 33, 39], ⟨157, true, (49353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 44, 20, 27, 41, 33, 28], ⟨568, true, (5091/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [64, 75, 25, 28, 40, 77, 36], ⟨468, true, (31893/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [65, 76, 26, 29, 48, 47, 67], ⟨678, true, (148753/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 76, 89, 22, 88, 39, 72], ⟨179, true, (16373/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 72, 24, 90, 46, 27], ⟨357, true, (77027/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 73, 25, 91, 44, 77, 3], ⟨478, true, (148891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [53, 74, 26, 92, 47, 5], ⟨578, true, (22007/125000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (22007/125000)⟩, ⟨478, true, (148891/1000000)⟩, ⟨357, true, (77027/500000)⟩, ⟨179, true, (16373/125000)⟩, ⟨678, true, (148753/1000000)⟩, ⟨468, true, (31893/200000)⟩, ⟨568, true, (5091/20000)⟩, ⟨157, true, (49353/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [54, 75, 27, 93, 15, 61, 73], ⟨178, false, (467051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [69, 7, 92, 18, 69], ⟨56, false, (105789/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [70, 8, 93, 19, 69, 14], ⟨689, false, (195237/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 3, 56, 96, 71], ⟨78, false, (607439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 95, 31, 100, 49, 94], ⟨236, true, (129031/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [14, 18, 87, 35, 14], ⟨156, false, (605841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 13, 84, 86, 52, 54, 21], ⟨78, true, (429963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [69, 10, 84, 85, 90, 64, 46], ⟨378, true, (77307/500000)⟩⟩]
def state73 : List Endpoint := [⟨378, true, (77307/500000)⟩, ⟨78, true, (429963/1000000)⟩, ⟨156, false, (605841/1000000)⟩, ⟨236, true, (129031/1000000)⟩, ⟨78, false, (607439/1000000)⟩, ⟨689, false, (195237/500000)⟩, ⟨56, false, (105789/200000)⟩, ⟨178, false, (467051/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 58, 83, 15, 46, 92, 37], ⟨347, true, (203571/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 81, 83, 9, 39, 67, 90], ⟨367, true, (106503/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [70, 82, 84, 10, 23, 83, 18], ⟨167, true, (159753/1000000)⟩⟩, ⟨.polynomial 53, [1, 86], ⟨35, true, (706353/1000000)⟩⟩, ⟨.polynomial 54, [87, 16], ⟨58, true, (748603/1000000)⟩⟩, ⟨.polynomial 56, [3, 88], ⟨135, true, (706353/1000000)⟩⟩, ⟨.polynomial 57, [108, 105, 19], ⟨48, true, (69093/200000)⟩⟩, ⟨.polynomial 62, [10, 100, 5], ⟨237, true, (164267/500000)⟩⟩]
def state74 : List Endpoint := [⟨237, true, (164267/500000)⟩, ⟨48, true, (69093/200000)⟩, ⟨135, true, (706353/1000000)⟩, ⟨58, true, (748603/1000000)⟩, ⟨35, true, (706353/1000000)⟩, ⟨167, true, (159753/1000000)⟩, ⟨367, true, (106503/1000000)⟩, ⟨347, true, (203571/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨237, true, (164267/500000)⟩, ⟨48, true, (69093/200000)⟩, ⟨135, true, (706353/1000000)⟩, ⟨58, true, (748603/1000000)⟩, ⟨35, true, (706353/1000000)⟩, ⟨167, true, (159753/1000000)⟩, ⟨367, true, (106503/1000000)⟩, ⟨347, true, (203571/1000000)⟩, ⟨378, true, (77307/500000)⟩, ⟨78, true, (429963/1000000)⟩, ⟨78, false, (607439/1000000)⟩, ⟨689, false, (195237/500000)⟩, ⟨56, false, (105789/200000)⟩, ⟨178, false, (467051/1000000)⟩, ⟨478, true, (148891/1000000)⟩, ⟨357, true, (77027/500000)⟩, ⟨179, true, (16373/125000)⟩, ⟨468, true, (31893/200000)⟩, ⟨568, true, (5091/20000)⟩, ⟨157, true, (49353/500000)⟩, ⟨169, true, (21849/100000)⟩, ⟨135, false, (869963/1000000)⟩, ⟨134, false, (89419/125000)⟩, ⟨146, true, (205907/1000000)⟩, ⟨18, true, (338147/1000000)⟩, ⟨568, false, (428877/1000000)⟩, ⟨56, true, (177309/500000)⟩, ⟨49, true, (25453/62500)⟩, ⟨45, true, (330629/1000000)⟩, ⟨25, true, (107631/250000)⟩, ⟨379, true, (67453/500000)⟩, ⟨59, true, (147023/1000000)⟩, ⟨14, true, (41861/200000)⟩, ⟨356, true, (85561/500000)⟩, ⟨38, true, (10903/100000)⟩, ⟨345, true, (130037/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 37, 38, 40, 41, 46, 48, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 65, [7, 30, 55], ⟨349, true, (431477/1000000)⟩⟩, ⟨.polynomial 66, [16, 31, 53], ⟨359, true, (9549/25000)⟩⟩, ⟨.polynomial 68, [62, 61, 22], ⟨139, true, (40449/100000)⟩⟩, ⟨.polynomial 69, [59, 58, 19], ⟨149, true, (39623/125000)⟩⟩, ⟨.polynomial 70, [18, 59, 54], ⟨489, true, (334891/1000000)⟩⟩, ⟨.polynomial 71, [24, 58, 10], ⟨156, true, (351459/1000000)⟩⟩, ⟨.polynomial 4, [78, 9, 35, 40, 55], ⟨28, true, (16623/125000)⟩⟩, ⟨.polynomial 6, [10, 76, 38, 31, 53], ⟨15, true, (2723/20000)⟩⟩]
def state75 : List Endpoint := [⟨15, true, (2723/20000)⟩, ⟨28, true, (16623/125000)⟩, ⟨156, true, (351459/1000000)⟩, ⟨489, true, (334891/1000000)⟩, ⟨149, true, (39623/125000)⟩, ⟨139, true, (40449/100000)⟩, ⟨359, true, (9549/25000)⟩, ⟨349, true, (431477/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 10, [43, 44, 69, 10, 30], ⟨358, true, (146559/1000000)⟩⟩, ⟨.polynomial 74, [70, 6, 8, 45, 31], ⟨389, true, (46837/200000)⟩⟩, ⟨.polynomial 97, [14, 67, 38, 1, 57], ⟨345, true, (130231/1000000)⟩⟩, ⟨.polynomial 77, [3, 26, 81, 13, 60], ⟨157, true, (98877/1000000)⟩⟩, ⟨.polynomial 78, [16, 65, 82, 45, 24], ⟨357, true, (154279/1000000)⟩⟩, ⟨.polynomial 79, [83, 31, 16, 66, 25], ⟨578, true, (22047/125000)⟩⟩, ⟨.polynomial 81, [40, 51, 82, 47, 39], ⟨36, true, (66129/500000)⟩⟩, ⟨.polynomial 82, [41, 66, 83, 9, 40], ⟨16, true, (153109/1000000)⟩⟩]
def state76 : List Endpoint := [⟨16, true, (153109/1000000)⟩, ⟨36, true, (66129/500000)⟩, ⟨578, true, (22047/125000)⟩, ⟨357, true, (154279/1000000)⟩, ⟨157, true, (98877/1000000)⟩, ⟨345, true, (130231/1000000)⟩, ⟨389, true, (46837/200000)⟩, ⟨358, true, (146559/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [9, 7, 19, 83, 61], ⟨38, true, (27291/250000)⟩⟩, ⟨.polynomial 85, [71, 2, 14, 43, 15, 1, 38], ⟨69, true, (246241/1000000)⟩⟩, ⟨.polynomial 86, [71, 1, 24, 21, 5, 86, 28], ⟨356, true, (171587/1000000)⟩⟩, ⟨.polynomial 27, [48, 75, 82, 51, 89, 85, 61], ⟨27, true, (122547/500000)⟩⟩, ⟨.polynomial 28, [46, 76, 73, 52, 90, 43, 62], ⟨67, true, (169467/1000000)⟩⟩, ⟨.polynomial 29, [13, 35, 45, 79, 24, 77, 61], ⟨47, true, (145053/1000000)⟩⟩, ⟨.polynomial 100, [18, 90, 91, 39, 49, 73, 33], ⟨14, true, (210471/1000000)⟩⟩, ⟨.polynomial 103, [15, 73, 77, 32, 92, 9, 36], ⟨59, true, (29569/200000)⟩⟩]
def state77 : List Endpoint := [⟨59, true, (29569/200000)⟩, ⟨14, true, (210471/1000000)⟩, ⟨47, true, (145053/1000000)⟩, ⟨67, true, (169467/1000000)⟩, ⟨27, true, (122547/500000)⟩, ⟨356, true, (171587/1000000)⟩, ⟨69, true, (246241/1000000)⟩, ⟨38, true, (27291/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [16, 74, 48, 76, 27, 40, 64], ⟨79, true, (42487/250000)⟩⟩, ⟨.polynomial 33, [27, 75, 61, 77, 16, 41, 65], ⟨379, true, (2699/20000)⟩⟩, ⟨.polynomial 34, [6, 96, 89], ⟨25, true, (215547/500000)⟩⟩, ⟨.polynomial 92, [12, 6, 33], ⟨37, true, (102057/250000)⟩⟩, ⟨.polynomial 35, [6, 98, 86], ⟨45, true, (331053/1000000)⟩⟩, ⟨.polynomial 93, [7, 4, 84], ⟨49, true, (408001/1000000)⟩⟩, ⟨.polynomial 36, [100, 9, 83], ⟨56, true, (355467/1000000)⟩⟩, ⟨.polynomial 104, [0, 78, 99], ⟨568, false, (107007/250000)⟩⟩]
def state78 : List Endpoint := [⟨568, false, (107007/250000)⟩, ⟨56, true, (355467/1000000)⟩, ⟨49, true, (408001/1000000)⟩, ⟨45, true, (331053/1000000)⟩, ⟨37, true, (102057/250000)⟩, ⟨25, true, (215547/500000)⟩, ⟨379, true, (2699/20000)⟩, ⟨79, true, (42487/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨568, false, (107007/250000)⟩, ⟨56, true, (355467/1000000)⟩, ⟨49, true, (408001/1000000)⟩, ⟨45, true, (331053/1000000)⟩, ⟨37, true, (102057/250000)⟩, ⟨25, true, (215547/500000)⟩, ⟨379, true, (2699/20000)⟩, ⟨59, true, (29569/200000)⟩, ⟨14, true, (210471/1000000)⟩, ⟨67, true, (169467/1000000)⟩, ⟨356, true, (171587/1000000)⟩, ⟨69, true, (246241/1000000)⟩, ⟨38, true, (27291/250000)⟩, ⟨16, true, (153109/1000000)⟩, ⟨36, true, (66129/500000)⟩, ⟨578, true, (22047/125000)⟩, ⟨357, true, (154279/1000000)⟩, ⟨157, true, (98877/1000000)⟩, ⟨345, true, (130231/1000000)⟩, ⟨389, true, (46837/200000)⟩, ⟨358, true, (146559/1000000)⟩, ⟨15, true, (2723/20000)⟩, ⟨489, true, (334891/1000000)⟩, ⟨149, true, (39623/125000)⟩, ⟨139, true, (40449/100000)⟩, ⟨237, true, (164267/500000)⟩, ⟨48, true, (69093/200000)⟩, ⟨135, true, (706353/1000000)⟩, ⟨58, true, (748603/1000000)⟩, ⟨35, true, (706353/1000000)⟩, ⟨167, true, (159753/1000000)⟩, ⟨367, true, (106503/1000000)⟩, ⟨378, true, (77307/500000)⟩, ⟨78, true, (429963/1000000)⟩, ⟨56, false, (105789/200000)⟩, ⟨179, true, (16373/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨149, false, (66334054667/126002000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 40, 41, 44, 48, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 37, [13, 68, 51], ⟨18, true, (339109/1000000)⟩⟩, ⟨.polynomial 95, [59, 57, 18], ⟨145, true, (284877/1000000)⟩⟩, ⟨.polynomial 46, [19, 55, 32], ⟨156, true, (35163/100000)⟩⟩, ⟨.polynomial 47, [18, 55, 53], ⟨589, true, (45297/125000)⟩⟩, ⟨.polynomial 50, [1, 46], ⟨146, true, (103209/500000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (715123/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨135, false, (869769/1000000)⟩⟩, ⟨.polynomial 52, [34], ⟨345, false, (293647/1000000)⟩⟩]
def state79 : List Endpoint := [⟨345, false, (293647/1000000)⟩, ⟨135, false, (869769/1000000)⟩, ⟨134, false, (715123/1000000)⟩, ⟨146, true, (103209/500000)⟩, ⟨589, true, (45297/125000)⟩, ⟨156, true, (35163/100000)⟩, ⟨145, true, (284877/1000000)⟩, ⟨18, true, (339109/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 18, 9, 22, 77, 32, 62], ⟨169, true, (109663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [58, 25, 79, 13, 30, 36], ⟨157, true, (3091/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 41, 19, 24, 38, 30, 25], ⟨568, true, (254993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [59, 70, 22, 25, 37, 72, 33], ⟨468, true, (79933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [60, 71, 23, 26, 45, 44, 62], ⟨678, true, (18633/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 66, 22, 83, 42, 23], ⟨357, true, (3859/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 67, 23, 84, 40, 71, 2], ⟨478, true, (29829/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [49, 68, 24, 85, 43, 4], ⟨578, true, (176453/1000000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (176453/1000000)⟩, ⟨478, true, (29829/200000)⟩, ⟨357, true, (3859/25000)⟩, ⟨678, true, (18633/125000)⟩, ⟨468, true, (79933/500000)⟩, ⟨568, true, (254993/1000000)⟩, ⟨157, true, (3091/31250)⟩, ⟨169, true, (109663/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [50, 69, 25, 86, 15, 56, 67], ⟨178, false, (466387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [64, 6, 85, 18, 64], ⟨56, false, (264251/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [65, 7, 86, 19, 64, 14], ⟨689, false, (194789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 3, 52, 89, 66], ⟨78, false, (303521/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 7, 88, 29, 92, 45, 87], ⟨236, true, (32271/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 18, 81, 31, 13, 63], ⟨456, false, (10163/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [65, 73, 59, 82, 28, 57, 72], ⟨679, true, (108023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 13, 79, 81, 49, 51, 22], ⟨78, true, (430741/1000000)⟩⟩]
def state81 : List Endpoint := [⟨78, true, (430741/1000000)⟩, ⟨679, true, (108023/1000000)⟩, ⟨456, false, (10163/31250)⟩, ⟨236, true, (32271/250000)⟩, ⟨78, false, (303521/500000)⟩, ⟨689, false, (194789/500000)⟩, ⟨56, false, (264251/500000)⟩, ⟨178, false, (466387/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [65, 59, 79, 80, 85, 60, 43], ⟨378, true, (77349/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 75, 77, 9, 35, 62, 84], ⟨367, true, (53283/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [65, 76, 78, 10, 23, 77, 17], ⟨167, true, (40039/250000)⟩⟩, ⟨.polynomial 53, [1, 80], ⟨35, true, (44151/62500)⟩⟩, ⟨.polynomial 54, [81, 15], ⟨58, true, (374457/500000)⟩⟩, ⟨.polynomial 55, [91, 6], ⟨249, true, (707873/1000000)⟩⟩, ⟨.polynomial 56, [4, 83], ⟨135, true, (44151/62500)⟩⟩, ⟨.polynomial 61, [10, 95, 41], ⟨235, true, (393671/1000000)⟩⟩]
def state82 : List Endpoint := [⟨235, true, (393671/1000000)⟩, ⟨135, true, (44151/62500)⟩, ⟨249, true, (707873/1000000)⟩, ⟨58, true, (374457/500000)⟩, ⟨35, true, (44151/62500)⟩, ⟨167, true, (40039/250000)⟩, ⟨367, true, (53283/500000)⟩, ⟨378, true, (77349/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 62, [11, 94, 6], ⟨237, true, (6573/20000)⟩⟩, ⟨.polynomial 66, [19, 39, 85], ⟨359, true, (38231/100000)⟩⟩, ⟨.polynomial 68, [94, 93, 25], ⟨139, true, (202663/500000)⟩⟩, ⟨.polynomial 70, [20, 90, 85], ⟨489, true, (67029/200000)⟩⟩, ⟨.polynomial 71, [26, 89, 9], ⟨156, true, (88017/250000)⟩⟩, ⟨.polynomial 4, [109, 8, 42, 49, 86], ⟨28, true, (66577/500000)⟩⟩, ⟨.polynomial 6, [9, 107, 45, 37, 84], ⟨15, true, (136663/1000000)⟩⟩, ⟨.polynomial 10, [57, 75, 100, 8, 33], ⟨358, true, (18337/125000)⟩⟩]
def state83 : List Endpoint := [⟨358, true, (18337/125000)⟩, ⟨15, true, (136663/1000000)⟩, ⟨28, true, (66577/500000)⟩, ⟨156, true, (88017/250000)⟩, ⟨489, true, (67029/200000)⟩, ⟨139, true, (202663/500000)⟩, ⟨359, true, (38231/100000)⟩, ⟨237, true, (6573/20000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨358, true, (18337/125000)⟩, ⟨15, true, (136663/1000000)⟩, ⟨28, true, (66577/500000)⟩, ⟨156, true, (88017/250000)⟩, ⟨489, true, (67029/200000)⟩, ⟨139, true, (202663/500000)⟩, ⟨359, true, (38231/100000)⟩, ⟨237, true, (6573/20000)⟩, ⟨235, true, (393671/1000000)⟩, ⟨135, true, (44151/62500)⟩, ⟨249, true, (707873/1000000)⟩, ⟨58, true, (374457/500000)⟩, ⟨35, true, (44151/62500)⟩, ⟨167, true, (40039/250000)⟩, ⟨367, true, (53283/500000)⟩, ⟨378, true, (77349/500000)⟩, ⟨78, true, (430741/1000000)⟩, ⟨456, false, (10163/31250)⟩, ⟨78, false, (303521/500000)⟩, ⟨689, false, (194789/500000)⟩, ⟨56, false, (264251/500000)⟩, ⟨178, false, (466387/1000000)⟩, ⟨357, true, (3859/25000)⟩, ⟨468, true, (79933/500000)⟩, ⟨568, true, (254993/1000000)⟩, ⟨135, false, (869769/1000000)⟩, ⟨146, true, (103209/500000)⟩, ⟨568, false, (107007/250000)⟩, ⟨56, true, (355467/1000000)⟩, ⟨49, true, (408001/1000000)⟩, ⟨45, true, (331053/1000000)⟩, ⟨25, true, (215547/500000)⟩, ⟨14, true, (210471/1000000)⟩, ⟨356, true, (171587/1000000)⟩, ⟨149, true, (39623/125000)⟩, ⟨179, true, (16373/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 26, 28, 29, 33, 35, 40, 41, 42, 43, 45, 48, 50, 63, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 97, [12, 56, 30, 0, 46], ⟨345, true, (130361/1000000)⟩⟩, ⟨.polynomial 77, [2, 23, 70, 10, 49], ⟨157, true, (99021/1000000)⟩⟩, ⟨.polynomial 78, [14, 54, 71, 35, 22], ⟨357, true, (154501/1000000)⟩⟩, ⟨.polynomial 79, [72, 27, 14, 55, 23], ⟨578, true, (11041/62500)⟩⟩, ⟨.polynomial 81, [32, 41, 71, 37, 31], ⟨36, true, (2657/20000)⟩⟩, ⟨.polynomial 82, [33, 55, 72, 8, 32], ⟨16, true, (15373/100000)⟩⟩, ⟨.polynomial 105, [70, 9, 69, 32, 23], ⟨126, true, (79853/500000)⟩⟩, ⟨.polynomial 83, [9, 7, 18, 73, 51], ⟨38, true, (109253/1000000)⟩⟩]
def state84 : List Endpoint := [⟨38, true, (109253/1000000)⟩, ⟨126, true, (79853/500000)⟩, ⟨16, true, (15373/100000)⟩, ⟨36, true, (2657/20000)⟩, ⟨578, true, (11041/62500)⟩, ⟨357, true, (154501/1000000)⟩, ⟨157, true, (99021/1000000)⟩, ⟨345, true, (130361/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 85, [61, 3, 13, 36, 14, 2, 33], ⟨69, true, (24743/100000)⟩⟩, ⟨.polynomial 86, [61, 1, 23, 20, 6, 76, 27], ⟨356, true, (171879/1000000)⟩⟩, ⟨.polynomial 27, [41, 65, 72, 42, 79, 75, 51], ⟨27, true, (61369/250000)⟩⟩, ⟨.polynomial 28, [39, 66, 63, 43, 80, 37, 52], ⟨67, true, (170023/1000000)⟩⟩, ⟨.polynomial 89, [83, 36, 20, 79, 43, 49, 60], ⟨268, true, (5017/40000)⟩⟩, ⟨.polynomial 100, [47, 80, 81, 36, 42, 63, 32], ⟨14, true, (211231/1000000)⟩⟩, ⟨.polynomial 103, [15, 63, 67, 30, 82, 10, 35], ⟨59, true, (148369/1000000)⟩⟩, ⟨.polynomial 33, [24, 64, 51, 66, 15, 50, 55], ⟨379, true, (67489/500000)⟩⟩]
def state85 : List Endpoint := [⟨379, true, (67489/500000)⟩, ⟨59, true, (148369/1000000)⟩, ⟨14, true, (211231/1000000)⟩, ⟨268, true, (5017/40000)⟩, ⟨67, true, (170023/1000000)⟩, ⟨27, true, (61369/250000)⟩, ⟨356, true, (171879/1000000)⟩, ⟨69, true, (24743/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 34, [5, 85, 78], ⟨25, true, (107869/250000)⟩⟩, ⟨.polynomial 92, [12, 5, 31], ⟨37, true, (409439/1000000)⟩⟩, ⟨.polynomial 36, [87, 6, 70], ⟨56, true, (356023/1000000)⟩⟩, ⟨.polynomial 104, [0, 65, 86], ⟨568, false, (26717/62500)⟩⟩, ⟨.polynomial 37, [14, 87, 70], ⟨18, true, (33973/100000)⟩⟩, ⟨.polynomial 95, [78, 76, 19], ⟨145, true, (285021/1000000)⟩⟩, ⟨.polynomial 46, [20, 74, 35], ⟨156, true, (352177/1000000)⟩⟩, ⟨.polynomial 50, [0, 64], ⟨146, true, (206739/1000000)⟩⟩]
def state86 : List Endpoint := [⟨146, true, (206739/1000000)⟩, ⟨156, true, (352177/1000000)⟩, ⟨145, true, (285021/1000000)⟩, ⟨18, true, (33973/100000)⟩, ⟨568, false, (26717/62500)⟩, ⟨56, true, (356023/1000000)⟩, ⟨37, true, (409439/1000000)⟩, ⟨25, true, (107869/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 51, [2], ⟨134, false, (714979/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨135, false, (869639/1000000)⟩⟩, ⟨.polynomial 52, [35], ⟨345, false, (18349/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 17, 8, 22, 95, 32, 80], ⟨169, true, (219863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 25, 97, 10, 29, 37], ⟨157, true, (99043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [67, 43, 17, 24, 40, 29, 25], ⟨568, true, (255279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [77, 88, 21, 25, 46, 45, 79], ⟨678, true, (9329/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 83, 19, 100, 43, 21], ⟨357, true, (19319/125000)⟩⟩]
def state87 : List Endpoint := [⟨357, true, (19319/125000)⟩, ⟨678, true, (9329/62500)⟩, ⟨568, true, (255279/1000000)⟩, ⟨157, true, (99043/1000000)⟩, ⟨169, true, (219863/1000000)⟩, ⟨345, false, (18349/62500)⟩, ⟨135, false, (869639/1000000)⟩, ⟨134, false, (714979/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨357, true, (19319/125000)⟩, ⟨678, true, (9329/62500)⟩, ⟨568, true, (255279/1000000)⟩, ⟨157, true, (99043/1000000)⟩, ⟨169, true, (219863/1000000)⟩, ⟨345, false, (18349/62500)⟩, ⟨135, false, (869639/1000000)⟩, ⟨134, false, (714979/1000000)⟩, ⟨146, true, (206739/1000000)⟩, ⟨156, true, (352177/1000000)⟩, ⟨18, true, (33973/100000)⟩, ⟨568, false, (26717/62500)⟩, ⟨56, true, (356023/1000000)⟩, ⟨25, true, (107869/250000)⟩, ⟨379, true, (67489/500000)⟩, ⟨59, true, (148369/1000000)⟩, ⟨14, true, (211231/1000000)⟩, ⟨268, true, (5017/40000)⟩, ⟨67, true, (170023/1000000)⟩, ⟨356, true, (171879/1000000)⟩, ⟨38, true, (109253/1000000)⟩, ⟨126, true, (79853/500000)⟩, ⟨345, true, (130361/1000000)⟩, ⟨489, true, (67029/200000)⟩, ⟨237, true, (6573/20000)⟩, ⟨249, true, (707873/1000000)⟩, ⟨58, true, (374457/500000)⟩, ⟨78, true, (430741/1000000)⟩, ⟨56, false, (264251/500000)⟩, ⟨149, true, (39623/125000)⟩, ⟨179, true, (16373/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨138, false, (27642685253867/50200000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 31, 36, 39, 42, 43, 48, 52, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [28, 45, 18, 60, 26, 2], ⟨578, true, (88353/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [41, 3, 59, 13, 41], ⟨56, false, (66027/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [42, 1, 29, 62, 42], ⟨78, false, (606789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 4, 61, 21, 65, 27, 60], ⟨236, true, (129117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [41, 47, 21, 25, 29, 33, 27], ⟨469, true, (365407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 14, 55, 24, 10, 40], ⟨456, false, (65019/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [42, 49, 38, 56, 20, 36, 48], ⟨679, true, (108027/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [41, 49, 51, 6, 26, 39, 56], ⟨367, true, (21321/200000)⟩⟩]
def state88 : List Endpoint := [⟨367, true, (21321/200000)⟩, ⟨679, true, (108027/1000000)⟩, ⟨456, false, (65019/200000)⟩, ⟨469, true, (365407/1000000)⟩, ⟨236, true, (129117/1000000)⟩, ⟨78, false, (606789/1000000)⟩, ⟨56, false, (66027/125000)⟩, ⟨578, true, (88353/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [42, 50, 52, 7, 17, 51, 12], ⟨167, true, (80207/500000)⟩⟩, ⟨.polynomial 53, [1, 54], ⟨35, true, (141291/200000)⟩⟩, ⟨.polynomial 54, [55, 11], ⟨58, true, (374557/500000)⟩⟩, ⟨.polynomial 55, [63, 4], ⟨249, true, (707877/1000000)⟩⟩, ⟨.polynomial 56, [4, 57], ⟨135, true, (141291/200000)⟩⟩, ⟨.polynomial 68, [63, 62, 17], ⟨139, true, (405863/1000000)⟩⟩, ⟨.polynomial 71, [17, 59, 5], ⟨156, true, (352457/1000000)⟩⟩, ⟨.polynomial 72, [60, 59, 8], ⟨569, true, (294027/1000000)⟩⟩]
def state89 : List Endpoint := [⟨569, true, (294027/1000000)⟩, ⟨156, true, (352457/1000000)⟩, ⟨139, true, (405863/1000000)⟩, ⟨135, true, (141291/200000)⟩, ⟨249, true, (707877/1000000)⟩, ⟨58, true, (374557/500000)⟩, ⟨35, true, (141291/200000)⟩, ⟨167, true, (80207/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 4, [78, 5, 29, 36, 57], ⟨28, true, (66633/500000)⟩⟩, ⟨.polynomial 6, [6, 76, 32, 27, 56], ⟨15, true, (4281/31250)⟩⟩, ⟨.polynomial 10, [40, 49, 69, 5, 25], ⟨358, true, (73393/500000)⟩⟩, ⟨.polynomial 77, [1, 19, 79, 6, 60], ⟨157, true, (99113/1000000)⟩⟩, ⟨.polynomial 78, [10, 65, 80, 39, 18], ⟨357, true, (154643/1000000)⟩⟩, ⟨.polynomial 79, [81, 23, 10, 66, 19], ⟨578, true, (176837/1000000)⟩⟩, ⟨.polynomial 81, [34, 54, 80, 41, 33], ⟨36, true, (33309/250000)⟩⟩, ⟨.polynomial 82, [35, 66, 81, 8, 34], ⟨16, true, (30827/200000)⟩⟩]
def state90 : List Endpoint := [⟨16, true, (30827/200000)⟩, ⟨36, true, (33309/250000)⟩, ⟨578, true, (176837/1000000)⟩, ⟨357, true, (154643/1000000)⟩, ⟨157, true, (99113/1000000)⟩, ⟨358, true, (73393/500000)⟩, ⟨15, true, (4281/31250)⟩, ⟨28, true, (66633/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨16, true, (30827/200000)⟩, ⟨36, true, (33309/250000)⟩, ⟨578, true, (176837/1000000)⟩, ⟨357, true, (154643/1000000)⟩, ⟨157, true, (99113/1000000)⟩, ⟨358, true, (73393/500000)⟩, ⟨28, true, (66633/500000)⟩, ⟨569, true, (294027/1000000)⟩, ⟨139, true, (405863/1000000)⟩, ⟨135, true, (141291/200000)⟩, ⟨249, true, (707877/1000000)⟩, ⟨58, true, (374557/500000)⟩, ⟨167, true, (80207/500000)⟩, ⟨367, true, (21321/200000)⟩, ⟨456, false, (65019/200000)⟩, ⟨469, true, (365407/1000000)⟩, ⟨236, true, (129117/1000000)⟩, ⟨78, false, (606789/1000000)⟩, ⟨56, false, (66027/125000)⟩, ⟨146, true, (206739/1000000)⟩, ⟨56, true, (356023/1000000)⟩, ⟨25, true, (107869/250000)⟩, ⟨14, true, (211231/1000000)⟩, ⟨149, true, (39623/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨145, false, (42415627713107/100400000000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59667945333/126002000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 32, 36, 37, 40, 53, 56, 57, 58, 59, 62, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 98, [41, 7, 40, 15, 14], ⟨269, true, (47161/250000)⟩⟩, ⟨.polynomial 83, [7, 6, 12, 44, 29], ⟨38, true, (10931/100000)⟩⟩, ⟨.polynomial 86, [34, 0, 15, 13, 5, 46, 19], ⟨356, true, (5377/31250)⟩⟩, ⟨.polynomial 27, [24, 37, 42, 25, 49, 45, 30], ⟨27, true, (245727/1000000)⟩⟩, ⟨.polynomial 28, [24, 38, 36, 26, 50, 23, 31], ⟨67, true, (170383/1000000)⟩⟩, ⟨.polynomial 34, [1, 51, 44], ⟨25, true, (431727/1000000)⟩⟩, ⟨.polynomial 36, [52, 1, 38], ⟨56, true, (356383/1000000)⟩⟩, ⟨.polynomial 37, [7, 51, 37], ⟨18, true, (68027/200000)⟩⟩]
def state91 : List Endpoint := [⟨18, true, (68027/200000)⟩, ⟨56, true, (356383/1000000)⟩, ⟨25, true, (431727/1000000)⟩, ⟨67, true, (170383/1000000)⟩, ⟨27, true, (245727/1000000)⟩, ⟨356, true, (5377/31250)⟩, ⟨38, true, (10931/100000)⟩, ⟨269, true, (47161/250000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 39, [24, 48, 5], ⟨235, true, (394181/1000000)⟩⟩, ⟨.polynomial 106, [25, 8, 45], ⟨239, true, (410761/1000000)⟩⟩, ⟨.polynomial 95, [45, 44, 14], ⟨145, true, (285113/1000000)⟩⟩, ⟨.polynomial 46, [15, 43, 23], ⟨156, true, (352527/1000000)⟩⟩, ⟨.polynomial 51, [1], ⟨134, false, (714887/1000000)⟩⟩, ⟨.polynomial 52, [22], ⟨345, false, (58709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [39, 27, 9, 15, 25, 19, 16], ⟨568, true, (127731/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [33, 47, 10, 61, 26, 0], ⟨578, true, (17687/100000)⟩⟩]
def state92 : List Endpoint := [⟨578, true, (17687/100000)⟩, ⟨568, true, (127731/500000)⟩, ⟨345, false, (58709/200000)⟩, ⟨134, false, (714887/1000000)⟩, ⟨156, true, (352527/1000000)⟩, ⟨145, true, (285113/1000000)⟩, ⟨239, true, (410761/1000000)⟩, ⟨235, true, (394181/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [42, 45, 47, 0, 13, 40, 52], ⟨367, true, (10663/100000)⟩⟩]
def state93 : List Endpoint := [⟨367, true, (10663/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-374557/500000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-68027/200000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-394181/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-410761/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-707877/1000000),[])]
def factor5 : Polynomial := [((-141291/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((714887/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((714887/1000000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-39623/125000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-30827/200000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-352527/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,4,5,7) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 9]), (-1,[1, 9]), (-1,[8])]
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
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-405863/1000000),[])]
def factor32 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-10663/100000),[])]
def factor34 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-5377/31250),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-356383/1000000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation42
def factor42 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation43
def factor43 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
def factor44 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-431727/1000000),[])]
def factor45 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (374557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((374557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (68027/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((68027/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (394181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((394181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (410761/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((410761/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (707877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((707877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (58709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((58709/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (714887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((714887/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (285113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((285113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (39623/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((39623/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (30827/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((30827/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (352527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((352527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (405863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((405863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (10663/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((10663/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (5377/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((5377/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (356383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((356383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation42.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation42.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨25, true, (431727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((431727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((199273/1000000),(355357/1000000)), ((209463/1000000),(199417/500000)), ((712621/1000000),(2593/3125)), ((664341/1000000),(337619/500000)), ((75719/100000),(208189/250000)), ((664341/1000000),(84803/125000)), ((530493/1000000),(115263/200000)), ((16903/50000),(75069/200000)), ((552031/1000000),(286443/500000)), ((757341/1000000),(190839/250000)), ((907991/1000000),1), ((149207/1000000),(56653/200000)), ((122701/500000),(321267/1000000)), ((985881/1000000),1)]

def box0 : Box := [((31/251),(13409/25000)), ((31/251),(232867/500000)), ((122193/200000),(220/251)), ((331582803/502000000),(220/251)), ((122193/200000),(220/251)), ((11591/25000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((274013/500000),(841123/1000000)), ((833721/1000000),1), ((31/251),(82999/250000)), ((31/251),(11837/31250)), ((763507/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(833721/1000000)⟩, ⟨0,11,false,(82999/250000)⟩, ⟨1,0,false,(13409/25000)⟩, ⟨1,5,true,(11591/25000)⟩, ⟨2,1,false,(241157/500000)⟩, ⟨3,1,false,(232867/500000)⟩, ⟨4,12,false,(11837/31250)⟩, ⟨4,13,true,(763507/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(476269/1000000)), ((31/251),(232867/500000)), ((122193/200000),(220/251)), ((331582803/502000000),(869491/1000000)), ((619063/1000000),(220/251)), ((11591/25000),(696731/1000000)), ((41309/125000),(87393/125000)), ((43301/200000),(134109/250000)), ((498021/1000000),(180341/250000)), ((163673/250000),(841123/1000000)), ((833721/1000000),1), ((31/251),(82999/250000)), ((31/251),(11837/31250)), ((40247/50000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(619063/1000000)⟩, ⟨6,3,false,(87487/100000)⟩, ⟨7,3,false,(869491/1000000)⟩, ⟨8,5,false,(696731/1000000)⟩, ⟨8,13,true,(40247/50000)⟩, ⟨9,0,false,(476269/1000000)⟩, ⟨10,7,false,(134109/250000)⟩, ⟨11,9,true,(163673/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(476269/1000000)), ((31/251),(232867/500000)), ((619063/1000000),(837761/1000000)), ((331582803/502000000),(696731/1000000)), ((619063/1000000),(220/251)), ((660523/1000000),(696731/1000000)), ((41309/125000),(337869/500000)), ((43301/200000),(483197/1000000)), ((498021/1000000),(143401/200000)), ((163673/250000),(838131/1000000)), ((833721/1000000),1), ((31/251),(82999/250000)), ((31/251),(11837/31250)), ((40247/50000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(337869/500000)⟩, ⟨13,9,false,(838131/1000000)⟩, ⟨14,7,false,(483197/1000000)⟩, ⟨15,8,false,(143401/200000)⟩, ⟨16,3,false,(696731/1000000)⟩, ⟨16,5,true,(660523/1000000)⟩, ⟨17,2,true,(619063/1000000)⟩, ⟨18,2,false,(837761/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(451209/1000000)), ((162239/1000000),(232867/500000)), ((660523/1000000),(837761/1000000)), ((331582803/502000000),(696731/1000000)), ((660523/1000000),(837761/1000000)), ((660523/1000000),(696731/1000000)), ((41309/125000),(337869/500000)), ((43301/200000),(483197/1000000)), ((498021/1000000),(335489/500000)), ((163673/250000),(838131/1000000)), ((833721/1000000),1), ((31/251),(82999/250000)), ((162239/1000000),(11837/31250)), ((428499/500000),1)]
def cutGroup3 : List Cut := [⟨19,4,false,(837761/1000000)⟩, ⟨20,0,false,(451209/1000000)⟩, ⟨20,12,true,(162239/1000000)⟩, ⟨21,1,true,(162239/1000000)⟩, ⟨22,4,true,(660523/1000000)⟩, ⟨23,8,false,(335489/500000)⟩, ⟨24,13,true,(428499/500000)⟩, ⟨25,2,true,(660523/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((137671/1000000),(89149/250000)), ((3327/20000),(22179/50000)), ((660523/1000000),(837761/1000000)), ((331582803/502000000),(696731/1000000)), ((660523/1000000),(837761/1000000)), ((660523/1000000),(696731/1000000)), ((41309/125000),(337869/500000)), ((43301/200000),(483197/1000000)), ((498021/1000000),(335489/500000)), ((163673/250000),(838131/1000000)), ((213737/250000),1), ((69257/500000),(154537/500000)), ((3327/20000),(11837/31250)), ((428499/500000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(137671/1000000)⟩, ⟨27,1,true,(3327/20000)⟩, ⟨0,10,true,(213737/250000)⟩, ⟨0,11,false,(154537/500000)⟩, ⟨1,0,false,(89149/250000)⟩, ⟨28,12,true,(3327/20000)⟩, ⟨29,11,true,(69257/500000)⟩, ⟨2,1,false,(22179/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((137671/1000000),(89149/250000)), ((3327/20000),(427/1000)), ((660523/1000000),(833399/1000000)), ((331582803/502000000),(696731/1000000)), ((660523/1000000),(837761/1000000)), ((660523/1000000),(173873/250000)), ((41309/125000),(337869/500000)), ((43301/200000),(483197/1000000)), ((498021/1000000),(335489/500000)), ((163673/250000),(838131/1000000)), ((861493/1000000),1), ((69257/500000),(154537/500000)), ((18613/100000),(71353/200000)), ((977507/1000000),1)]
def cutGroup5 : List Cut := [⟨3,1,false,(427/1000)⟩, ⟨4,12,false,(71353/200000)⟩, ⟨30,2,false,(833399/1000000)⟩, ⟨30,10,true,(861493/1000000)⟩, ⟨31,12,true,(18613/100000)⟩, ⟨31,13,true,(21619/25000)⟩, ⟨8,5,false,(173873/250000)⟩, ⟨8,13,true,(977507/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((137671/1000000),(89149/250000)), ((3327/20000),(427/1000)), ((660523/1000000),(833399/1000000)), ((331582803/502000000),(696731/1000000)), ((660523/1000000),(837761/1000000)), ((660523/1000000),(173873/250000)), ((371493/1000000),(663443/1000000)), ((28873/125000),(232133/500000)), ((552031/1000000),(335489/500000)), ((753523/1000000),(838131/1000000)), ((861493/1000000),1), ((69257/500000),(154537/500000)), ((18613/100000),(71353/200000)), ((977507/1000000),1)]
def cutGroup6 : List Cut := [⟨32,6,true,(90747/250000)⟩, ⟨33,6,false,(33211/50000)⟩, ⟨34,6,false,(663443/1000000)⟩, ⟨11,9,true,(753523/1000000)⟩, ⟨35,6,true,(371493/1000000)⟩, ⟨35,7,false,(232133/500000)⟩, ⟨36,8,true,(552031/1000000)⟩, ⟨37,7,true,(28873/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((137671/1000000),(89149/250000)), ((3327/20000),(427/1000)), ((660523/1000000),(833399/1000000)), ((664341/1000000),(696731/1000000)), ((660523/1000000),(837761/1000000)), ((660523/1000000),(173873/250000)), ((46687/125000),(126061/200000)), ((28873/125000),(458167/1000000)), ((552031/1000000),(286443/500000)), ((753523/1000000),(190839/250000)), ((861493/1000000),1), ((69257/500000),(154537/500000)), ((122701/500000),(71353/200000)), ((985881/1000000),1)]
def cutGroup7 : List Cut := [⟨38,6,true,(46687/125000)⟩, ⟨12,6,false,(126061/200000)⟩, ⟨13,3,true,(664341/1000000)⟩, ⟨13,8,false,(286443/500000)⟩, ⟨13,9,false,(190839/250000)⟩, ⟨13,12,true,(122701/500000)⟩, ⟨13,13,true,(985881/1000000)⟩, ⟨14,7,false,(458167/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((6971/50000),(89149/250000)), ((3327/20000),(427/1000)), ((712621/1000000),(833399/1000000)), ((664341/1000000),(173873/250000)), ((712621/1000000),(833399/1000000)), ((664341/1000000),(173873/250000)), ((46687/125000),(126061/200000)), ((28873/125000),(458167/1000000)), ((552031/1000000),(286443/500000)), ((753523/1000000),(190839/250000)), ((861493/1000000),1), ((69257/500000),(56653/200000)), ((122701/500000),(321267/1000000)), ((985881/1000000),1)]
def cutGroup8 : List Cut := [⟨39,11,false,(56653/200000)⟩, ⟨39,12,false,(321267/1000000)⟩, ⟨15,4,true,(712621/1000000)⟩, ⟨16,3,false,(173873/250000)⟩, ⟨16,5,true,(664341/1000000)⟩, ⟨17,2,true,(712621/1000000)⟩, ⟨17,4,false,(833399/1000000)⟩, ⟨40,0,true,(6971/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((69871/500000),(89149/250000)), ((209463/1000000),(427/1000)), ((712621/1000000),(208189/250000)), ((664341/1000000),(173873/250000)), ((712621/1000000),(208189/250000)), ((664341/1000000),(173873/250000)), ((54583/125000),(126061/200000)), ((16903/50000),(458167/1000000)), ((552031/1000000),(286443/500000)), ((753523/1000000),(190839/250000)), ((861493/1000000),1), ((6971/50000),(56653/200000)), ((122701/500000),(321267/1000000)), ((985881/1000000),1)]
def cutGroup9 : List Cut := [⟨41,11,true,(6971/50000)⟩, ⟨18,2,false,(208189/250000)⟩, ⟨19,4,false,(208189/250000)⟩, ⟨21,1,true,(41811/250000)⟩, ⟨42,7,true,(16903/50000)⟩, ⟨43,6,true,(54583/125000)⟩, ⟨26,0,true,(69871/500000)⟩, ⟨44,1,true,(209463/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((69871/500000),(355357/1000000)), ((209463/1000000),(199417/500000)), ((712621/1000000),(2593/3125)), ((664341/1000000),(173873/250000)), ((712621/1000000),(208189/250000)), ((664341/1000000),(43241/62500)), ((54583/125000),(126061/200000)), ((16903/50000),(458167/1000000)), ((552031/1000000),(286443/500000)), ((753523/1000000),(190839/250000)), ((907991/1000000),1), ((149207/1000000),(56653/200000)), ((122701/500000),(321267/1000000)), ((985881/1000000),1)]
def cutGroup10 : List Cut := [⟨0,10,true,(870489/1000000)⟩, ⟨1,0,false,(355357/1000000)⟩, ⟨29,11,true,(149207/1000000)⟩, ⟨3,1,false,(84399/200000)⟩, ⟨4,1,false,(199417/500000)⟩, ⟨30,2,false,(2593/3125)⟩, ⟨30,10,true,(907991/1000000)⟩, ⟨8,5,false,(43241/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((199273/1000000),(355357/1000000)), ((209463/1000000),(199417/500000)), ((712621/1000000),(2593/3125)), ((664341/1000000),(337619/500000)), ((75719/100000),(208189/250000)), ((664341/1000000),(84803/125000)), ((483003/1000000),(115263/200000)), ((16903/50000),(226271/500000)), ((552031/1000000),(286443/500000)), ((757341/1000000),(190839/250000)), ((907991/1000000),1), ((149207/1000000),(56653/200000)), ((122701/500000),(321267/1000000)), ((985881/1000000),1)]
def cutGroup11 : List Cut := [⟨32,6,true,(483003/1000000)⟩, ⟨33,6,false,(115263/200000)⟩, ⟨45,4,true,(75719/100000)⟩, ⟨45,7,false,(226271/500000)⟩, ⟨11,3,false,(337619/500000)⟩, ⟨11,5,false,(84803/125000)⟩, ⟨11,9,true,(757341/1000000)⟩, ⟨35,0,true,(199273/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨35,6,true,(530493/1000000)⟩, ⟨35,7,false,(75069/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  exact coordinate_false p hbox hs hstate93


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(498021/1000000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(331582803/502000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmmpmmmpmh.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpmhh
