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

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmpmhl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpmhl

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

def splitBox : Box := [((31/251),(552799/1000000)), ((31/251),(485431/1000000)), ((122193/200000),(220/251)), ((444553/1000000),(331582803/502000000)), ((122193/200000),(220/251)), ((447201/1000000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((274013/500000),(841123/1000000)), ((818457/1000000),1), ((31/251),(343169/1000000)), ((31/251),(31039/62500)), ((378199/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((2070287779481/25100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((121319994651/15687500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-9962714223/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((41792040597/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2691473040018427/31500500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1542264419519/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-59027162794471/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11817269152301/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-101542014999/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((47489243267/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-219010132989/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4003346918129/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((15778101505799/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,0,3) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht14 (by rfl)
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((34153345553021/50200000000000))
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((33121591153021/50200000000000))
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

def seeds : List Endpoint := [⟨589, false, (21737733581/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨378, false, (365985165841/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨134, false, (74752177446979/100400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨245, false, (33121591153021/50200000000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨45, false, (34153345553021/50200000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40775437349/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (60751218483171/100400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (21431748146133/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (1803728606047329/15750250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (8574662224177/62750000000000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (55739447339/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (7178291707/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21737733581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21737733581/31500500000))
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
    cap_seed hs (5,1,8) true (52701329019/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52701329019/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (67073667007937721/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((67073667007937721/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (75891882721093/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((75891882721093/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (289265186194971/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((289265186194971/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (139335109/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((139335109/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (365985165841/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((365985165841/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (17917815694591729/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((17917815694591729/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (74752177446979/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((74752177446979/100400000000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (107079066893/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((107079066893/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (33121591153021/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((33121591153021/50200000000000))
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
    cap_seed hs (0,4,8) false (269582803/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((269582803/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (34153345553021/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((34153345553021/50200000000000))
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
    cap_seed hs (0,3,4) true (40775437349/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((40775437349/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (60751218483171/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((60751218483171/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1803728606047329/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1803728606047329/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (8574662224177/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-8574662224177/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (111664891/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-111664891/251000000))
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
    floor_seed hs (2,4,1) true (55739447339/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-55739447339/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (22225562651/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-22225562651/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (7178291707/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-7178291707/63001000000))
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
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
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
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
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
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 4 7 8 9
def clause : Clause := [[(1,[478, 269]), (-1,[789, 246]), (-1,[489, 267]), (-1,[479, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,5,4,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 86, 70], ⟨25, true, (299939/1000000)⟩⟩, ⟨.polynomial 1, [75, 72, 49], ⟨245, true, (7513/25000)⟩⟩, ⟨.polynomial 2, [72, 69, 41], ⟨125, true, (421167/1000000)⟩⟩, ⟨.polynomial 3, [101, 91, 99, 96, 31], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [97, 84, 96, 91, 26], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [96, 88, 94, 93, 27], ⟨14, true, (70949/500000)⟩⟩, ⟨.polynomial 6, [91, 88, 90, 89, 26], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [82, 78, 81, 4, 25], ⟨126, true, (61109/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (61109/500000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (70949/500000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (421167/1000000)⟩, ⟨245, true, (7513/25000)⟩, ⟨25, true, (299939/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [106, 66, 101, 84, 27], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [86, 69, 85, 70, 16], ⟨234, true, (105619/1000000)⟩⟩, ⟨.polynomial 10, [73, 64, 70, 69, 21], ⟨358, true, (132967/1000000)⟩⟩, ⟨.polynomial 11, [1, 52, 83, 71, 21], ⟨248, true, (132219/1000000)⟩⟩, ⟨.polynomial 12, [105, 82, 98, 91, 40], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [99, 82, 98, 83, 41], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [107, 60, 105, 3, 36], ⟨345, true, (63577/500000)⟩⟩, ⟨.polynomial 15, [8, 48, 100, 52, 17], ⟨59, true, (27897/250000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (27897/250000)⟩, ⟨345, true, (63577/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (132219/1000000)⟩, ⟨358, true, (132967/1000000)⟩, ⟨234, true, (105619/1000000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 53, 98, 75, 24], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 17, [90, 47, 81, 59, 21], ⟨279, true, (17163/100000)⟩⟩, ⟨.polynomial 18, [9, 64, 103, 78, 41], ⟨358, true, (68509/500000)⟩⟩, ⟨.polynomial 19, [56, 10, 72, 104, 76, 102, 28], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 20, [55, 11, 70, 105, 77, 100, 40], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 21, [53, 20, 101, 18, 104, 92, 36], ⟨16, true, (56971/500000)⟩⟩, ⟨.polynomial 22, [78, 92, 74, 19, 77, 93, 41], ⟨167, true, (48981/500000)⟩⟩, ⟨.polynomial 23, [79, 91, 73, 20, 76, 94, 42], ⟨169, true, (60467/500000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (60467/500000)⟩, ⟨167, true, (48981/500000)⟩, ⟨16, true, (56971/500000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨358, true, (68509/500000)⟩, ⟨279, true, (17163/100000)⟩, ⟨15, true, (21567/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 22, 65, 94, 66, 93, 38], ⟨478, true, (53017/500000)⟩⟩, ⟨.polynomial 25, [112, 78, 60, 21, 9, 81, 34], ⟨69, true, (134413/1000000)⟩⟩, ⟨.polynomial 26, [14, 76, 67, 104, 98, 77, 38], ⟨346, true, (29317/250000)⟩⟩, ⟨.polynomial 27, [26, 71, 97, 21, 113, 102, 33], ⟨27, true, (74363/500000)⟩⟩, ⟨.polynomial 28, [11, 3, 111, 75, 113, 72, 30], ⟨47, true, (60921/500000)⟩⟩, ⟨.polynomial 29, [120, 61, 75, 7, 118, 69, 51], ⟨146, true, (13833/100000)⟩⟩, ⟨.polynomial 30, [11, 111, 115, 82, 21, 66, 56], ⟨678, true, (12311/125000)⟩⟩, ⟨.polynomial 31, [69, 81, 85, 66, 12, 7, 40], ⟨689, true, (153013/1000000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (153013/1000000)⟩, ⟨678, true, (12311/125000)⟩, ⟨146, true, (13833/100000)⟩, ⟨47, true, (60921/500000)⟩, ⟨27, true, (74363/500000)⟩, ⟨346, true, (29317/250000)⟩, ⟨69, true, (134413/1000000)⟩, ⟨478, true, (53017/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨689, true, (153013/1000000)⟩, ⟨678, true, (12311/125000)⟩, ⟨146, true, (13833/100000)⟩, ⟨47, true, (60921/500000)⟩, ⟨27, true, (74363/500000)⟩, ⟨346, true, (29317/250000)⟩, ⟨69, true, (134413/1000000)⟩, ⟨478, true, (53017/500000)⟩, ⟨169, true, (60467/500000)⟩, ⟨167, true, (48981/500000)⟩, ⟨16, true, (56971/500000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨358, true, (68509/500000)⟩, ⟨279, true, (17163/100000)⟩, ⟨345, true, (63577/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨248, true, (132219/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (61109/500000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨125, true, (421167/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨245, false, (33121591153021/50200000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨45, false, (34153345553021/50200000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40775437349/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (60751218483171/100400000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 27, 29, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 74, 75, 76, 77, 78, 79, 81, 82, 84, 86, 88, 91, 92, 94, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 110, 112, 114, 117, 118, 119, 121, 122, 123, 125, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 48, 64, 55, 67, 49, 28], ⟨379, true, (412/3125)⟩⟩, ⟨.polynomial 33, [85, 49, 53, 13, 84, 1, 24], ⟨67, true, (101351/1000000)⟩⟩, ⟨.polynomial 34, [6, 85, 74], ⟨25, true, (167363/500000)⟩⟩, ⟨.polynomial 35, [86, 1, 55], ⟨56, true, (287351/1000000)⟩⟩, ⟨.polynomial 36, [87, 44, 20], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 37, [15, 85, 55], ⟨18, true, (149971/500000)⟩⟩, ⟨.polynomial 38, [4, 86, 7], ⟨78, true, (292839/1000000)⟩⟩, ⟨.polynomial 39, [86, 80, 18], ⟨235, true, (320179/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨78, true, (292839/1000000)⟩, ⟨18, true, (149971/500000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (287351/1000000)⟩, ⟨25, true, (167363/500000)⟩, ⟨67, true, (101351/1000000)⟩, ⟨379, true, (412/3125)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [80, 22, 59], ⟨259, true, (35763/100000)⟩⟩, ⟨.polynomial 41, [26, 8, 60], ⟨359, true, (355983/1000000)⟩⟩, ⟨.polynomial 42, [75, 73, 19], ⟨137, true, (141981/500000)⟩⟩, ⟨.polynomial 43, [76, 73, 19], ⟨139, true, (153467/500000)⟩⟩, ⟨.polynomial 44, [19, 67, 60], ⟨489, true, (146017/500000)⟩⟩, ⟨.polynomial 45, [67, 65, 22], ⟨156, true, (141981/500000)⟩⟩, ⟨.polynomial 46, [30, 65, 62], ⟨589, true, (317143/1000000)⟩⟩, ⟨.polynomial 47, [106, 56], ⟨28, true, (6627/50000)⟩⟩]
def state5 : List Endpoint := [⟨28, true, (6627/50000)⟩, ⟨589, true, (317143/1000000)⟩, ⟨156, true, (141981/500000)⟩, ⟨489, true, (146017/500000)⟩, ⟨139, true, (153467/500000)⟩, ⟨137, true, (141981/500000)⟩, ⟨359, true, (355983/1000000)⟩, ⟨259, true, (35763/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [7, 62], ⟨59, true, (116413/1000000)⟩⟩, ⟨.polynomial 49, [11, 58], ⟨14, true, (142489/1000000)⟩⟩, ⟨.polynomial 50, [12, 13], ⟨17, true, (108673/1000000)⟩⟩, ⟨.polynomial 51, [80], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 52, [35], ⟨135, false, (436423/500000)⟩⟩, ⟨.polynomial 52, [87], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [69, 98, 108, 111, 68, 64], ⟨56, false, (582467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [69, 95, 106, 27, 115, 67], ⟨37, false, (627687/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨56, false, (582467/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (436423/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨17, true, (108673/1000000)⟩, ⟨14, true, (142489/1000000)⟩, ⟨59, true, (116413/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [70, 96, 107, 28, 8, 64], ⟨78, false, (311179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 97, 108, 29, 113, 17], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [72, 98, 109, 30, 45, 103, 39], ⟨378, true, (103053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [72, 32, 113, 48, 8, 16, 84], ⟨167, true, (123279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 39, 24, 49, 109, 16, 81], ⟨169, true, (2549/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 91, 35, 50, 114, 96, 16], ⟨468, true, (6931/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [73, 92, 36, 51, 112, 43, 15], ⟨568, true, (110937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [74, 93, 37, 52, 24, 4, 79], ⟨678, true, (117031/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (117031/1000000)⟩, ⟨568, true, (110937/500000)⟩, ⟨468, true, (6931/50000)⟩, ⟨169, true, (2549/15625)⟩, ⟨167, true, (123279/1000000)⟩, ⟨378, true, (103053/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (311179/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [74, 92, 115, 35, 113, 88, 85], ⟨179, true, (4737/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [10, 85, 31, 116, 118, 92, 3], ⟨478, true, (129981/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [11, 86, 32, 117, 116, 3], ⟨578, true, (146233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [75, 4, 115, 31, 75], ⟨56, false, (561621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [75, 86, 116, 46, 123, 97, 95], ⟨456, true, (148057/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 5, 117, 35, 129, 115, 114], ⟨236, true, (60397/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 1, 111, 114, 112, 29], ⟨269, true, (14823/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 41, 59, 115, 116, 106, 103], ⟨368, true, (56677/500000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (56677/500000)⟩, ⟨269, true, (14823/100000)⟩, ⟨236, true, (60397/500000)⟩, ⟨456, true, (148057/1000000)⟩, ⟨56, false, (561621/1000000)⟩, ⟨578, true, (146233/1000000)⟩, ⟨478, true, (129981/1000000)⟩, ⟨179, true, (4737/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (56677/500000)⟩, ⟨269, true, (14823/100000)⟩, ⟨236, true, (60397/500000)⟩, ⟨56, false, (561621/1000000)⟩, ⟨578, true, (146233/1000000)⟩, ⟨478, true, (129981/1000000)⟩, ⟨179, true, (4737/40000)⟩, ⟨568, true, (110937/500000)⟩, ⟨468, true, (6931/50000)⟩, ⟨169, true, (2549/15625)⟩, ⟨167, true, (123279/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (311179/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (436423/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨14, true, (142489/1000000)⟩, ⟨59, true, (116413/1000000)⟩, ⟨28, true, (6627/50000)⟩, ⟨156, true, (141981/500000)⟩, ⟨489, true, (146017/500000)⟩, ⟨139, true, (153467/500000)⟩, ⟨137, true, (141981/500000)⟩, ⟨359, true, (355983/1000000)⟩, ⟨18, true, (149971/500000)⟩, ⟨56, true, (287351/1000000)⟩, ⟨25, true, (167363/500000)⟩, ⟨379, true, (412/3125)⟩, ⟨689, true, (153013/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨358, true, (68509/500000)⟩, ⟨279, true, (17163/100000)⟩, ⟨345, true, (63577/500000)⟩, ⟨248, true, (132219/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (61109/500000)⟩, ⟨125, true, (421167/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨45, false, (34153345553021/50200000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40775437349/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 34, 36, 37, 39, 40, 51, 53, 54, 55, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 125, 126, 127, 130, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [48, 61, 78, 36, 84, 68, 5], ⟨467, true, (59957/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [49, 62, 79, 37, 84, 68, 22], ⟨469, true, (5134/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [50, 63, 80, 38, 34, 8, 62], ⟨679, true, (104937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 32, 4, 81, 97, 28, 91], ⟨16, true, (127997/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 24, 78, 34, 99, 31, 98], ⟨26, true, (23751/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 70, 28, 16, 100, 32, 99], ⟨27, true, (4291/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [51, 15, 78, 80, 81, 30], ⟨356, true, (141519/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [52, 16, 79, 81, 22, 71], ⟨156, false, (625023/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, false, (625023/1000000)⟩, ⟨356, true, (141519/1000000)⟩, ⟨27, true, (4291/25000)⟩, ⟨26, true, (23751/200000)⟩, ⟨16, true, (127997/1000000)⟩, ⟨679, true, (104937/1000000)⟩, ⟨469, true, (5134/15625)⟩, ⟨467, true, (59957/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 73, 76, 79, 100, 34, 4], ⟨67, true, (65711/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 74, 77, 80, 100, 98, 34], ⟨78, true, (352033/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 75, 78, 81, 18, 17, 71], ⟨678, true, (122233/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [52, 71, 77, 16, 28, 36, 99], ⟨17, true, (689/5000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [53, 72, 78, 17, 46, 62], ⟨247, false, (547137/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [5, 23, 76, 78, 44, 86, 13], ⟨378, true, (35667/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [53, 11, 76, 77, 84, 22, 35], ⟨478, true, (65783/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [53, 75, 77, 19, 90, 88, 37], ⟨137, true, (21303/62500)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (21303/62500)⟩, ⟨478, true, (65783/500000)⟩, ⟨378, true, (35667/250000)⟩, ⟨247, false, (547137/1000000)⟩, ⟨17, true, (689/5000)⟩, ⟨678, true, (122233/1000000)⟩, ⟨78, true, (352033/1000000)⟩, ⟨67, true, (65711/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 76, 78, 20, 9, 16, 88], ⟨367, true, (102281/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [55, 77, 79, 21, 37, 78, 26], ⟨167, true, (133597/1000000)⟩⟩, ⟨.polynomial 53, [101, 59], ⟨289, true, (25483/62500)⟩⟩, ⟨.polynomial 54, [2, 82], ⟨35, true, (702131/1000000)⟩⟩, ⟨.polynomial 55, [83, 9], ⟨58, true, (722083/1000000)⟩⟩, ⟨.polynomial 56, [100, 18], ⟨249, true, (704787/1000000)⟩⟩, ⟨.polynomial 57, [5, 85], ⟨135, true, (702131/1000000)⟩⟩, ⟨.polynomial 58, [18, 115, 108], ⟨24, true, (60951/200000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (60951/200000)⟩, ⟨135, true, (702131/1000000)⟩, ⟨249, true, (704787/1000000)⟩, ⟨58, true, (722083/1000000)⟩, ⟨35, true, (702131/1000000)⟩, ⟨289, true, (25483/62500)⟩, ⟨167, true, (133597/1000000)⟩, ⟨367, true, (102281/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [18, 114, 105], ⟨25, true, (8941/25000)⟩⟩, ⟨.polynomial 59, [117, 112, 33], ⟨48, true, (16231/50000)⟩⟩, ⟨.polynomial 60, [116, 17, 89], ⟨56, true, (158711/500000)⟩⟩, ⟨.polynomial 61, [23, 114, 88], ⟨18, true, (313997/1000000)⟩⟩, ⟨.polynomial 62, [30, 110, 21], ⟨235, true, (355313/1000000)⟩⟩, ⟨.polynomial 63, [31, 108, 12], ⟨237, true, (12643/40000)⟩⟩, ⟨.polynomial 64, [32, 31, 102], ⟨239, true, (45253/125000)⟩⟩, ⟨.polynomial 65, [116, 110, 30], ⟨247, true, (152957/500000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (152957/500000)⟩, ⟨239, true, (45253/125000)⟩, ⟨237, true, (12643/40000)⟩, ⟨235, true, (355313/1000000)⟩, ⟨18, true, (313997/1000000)⟩, ⟨56, true, (158711/500000)⟩, ⟨48, true, (16231/50000)⟩, ⟨25, true, (8941/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, true, (152957/500000)⟩, ⟨239, true, (45253/125000)⟩, ⟨237, true, (12643/40000)⟩, ⟨235, true, (355313/1000000)⟩, ⟨18, true, (313997/1000000)⟩, ⟨56, true, (158711/500000)⟩, ⟨48, true, (16231/50000)⟩, ⟨25, true, (8941/25000)⟩, ⟨24, true, (60951/200000)⟩, ⟨135, true, (702131/1000000)⟩, ⟨249, true, (704787/1000000)⟩, ⟨58, true, (722083/1000000)⟩, ⟨35, true, (702131/1000000)⟩, ⟨289, true, (25483/62500)⟩, ⟨167, true, (133597/1000000)⟩, ⟨367, true, (102281/1000000)⟩, ⟨137, true, (21303/62500)⟩, ⟨478, true, (65783/500000)⟩, ⟨378, true, (35667/250000)⟩, ⟨247, false, (547137/1000000)⟩, ⟨17, true, (689/5000)⟩, ⟨78, true, (352033/1000000)⟩, ⟨67, true, (65711/500000)⟩, ⟨27, true, (4291/25000)⟩, ⟨16, true, (127997/1000000)⟩, ⟨679, true, (104937/1000000)⟩, ⟨469, true, (5134/15625)⟩, ⟨368, true, (56677/500000)⟩, ⟨236, true, (60397/500000)⟩, ⟨56, false, (561621/1000000)⟩, ⟨179, true, (4737/40000)⟩, ⟨568, true, (110937/500000)⟩, ⟨169, true, (2549/15625)⟩, ⟨357, true, (136693/1000000)⟩, ⟨78, false, (311179/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (436423/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (116413/1000000)⟩, ⟨28, true, (6627/50000)⟩, ⟨379, true, (412/3125)⟩, ⟨345, true, (63577/500000)⟩, ⟨248, true, (132219/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨125, true, (421167/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨158, false, (52701329019/63001000000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨45, false, (34153345553021/50200000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40775437349/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 29, 30, 32, 34, 35, 38, 39, 41, 43, 44, 45, 46, 47, 48, 50, 51, 60, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 106, 108, 109, 111, 112, 113, 114, 117, 118, 119, 120, 122, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [33, 41, 68], ⟨359, true, (361533/1000000)⟩⟩, ⟨.polynomial 67, [79, 28, 68], ⟨138, true, (149677/500000)⟩⟩, ⟨.polynomial 68, [80, 79, 34], ⟨139, true, (21821/62500)⟩⟩, ⟨.polynomial 69, [76, 75, 33], ⟨149, true, (12177/40000)⟩⟩, ⟨.polynomial 70, [21, 76, 70], ⟨489, true, (158783/500000)⟩⟩, ⟨.polynomial 71, [76, 74, 19], ⟨156, true, (319597/1000000)⟩⟩, ⟨.polynomial 72, [75, 74, 31], ⟨569, true, (290937/1000000)⟩⟩, ⟨.polynomial 4, [19, 94, 51, 12, 66], ⟨36, true, (1097/10000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (1097/10000)⟩, ⟨569, true, (290937/1000000)⟩, ⟨156, true, (319597/1000000)⟩, ⟨489, true, (158783/500000)⟩, ⟨149, true, (12177/40000)⟩, ⟨139, true, (21821/62500)⟩, ⟨138, true, (149677/500000)⟩, ⟨359, true, (361533/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [19, 96, 47, 12, 66], ⟨15, true, (1479/12500)⟩⟩, ⟨.polynomial 73, [95, 19, 10, 52, 62], ⟨234, true, (8087/62500)⟩⟩, ⟨.polynomial 10, [52, 8, 89, 19, 48], ⟨358, true, (143359/1000000)⟩⟩, ⟨.polynomial 11, [1, 6, 21, 90, 63], ⟨248, true, (149977/1000000)⟩⟩, ⟨.polynomial 74, [92, 7, 91, 8, 64], ⟨148, true, (238519/1000000)⟩⟩, ⟨.polynomial 12, [25, 96, 102, 16, 78], ⟨357, true, (5701/40000)⟩⟩, ⟨.polynomial 14, [26, 89, 105, 3, 73], ⟨345, true, (661/5000)⟩⟩, ⟨.polynomial 75, [6, 1, 104, 24, 78], ⟨157, true, (93739/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (93739/1000000)⟩, ⟨345, true, (661/5000)⟩, ⟨357, true, (5701/40000)⟩, ⟨148, true, (238519/1000000)⟩, ⟨248, true, (149977/1000000)⟩, ⟨358, true, (143359/1000000)⟩, ⟨234, true, (8087/62500)⟩, ⟨15, true, (1479/12500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [105, 47, 27, 85, 45], ⟨578, true, (156311/1000000)⟩⟩, ⟨.polynomial 77, [57, 6, 28, 103, 72], ⟨38, true, (13193/125000)⟩⟩, ⟨.polynomial 78, [28, 84, 31, 90, 66], ⟨279, true, (194363/1000000)⟩⟩, ⟨.polynomial 79, [89, 11, 16, 24, 18, 43, 56], ⟨69, true, (23959/125000)⟩⟩, ⟨.polynomial 80, [65, 107, 14, 60, 104, 24, 79], ⟨126, true, (31583/250000)⟩⟩, ⟨.polynomial 81, [90, 3, 36, 32, 7, 108, 55], ⟨356, true, (155739/1000000)⟩⟩, ⟨.polynomial 82, [97, 50, 11, 107, 101, 106, 58], ⟨268, true, (54273/500000)⟩⟩, ⟨.polynomial 83, [89, 108, 18, 104, 95, 0, 72], ⟨269, true, (159669/1000000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (159669/1000000)⟩, ⟨268, true, (54273/500000)⟩, ⟨356, true, (155739/1000000)⟩, ⟨126, true, (31583/250000)⟩, ⟨69, true, (23959/125000)⟩, ⟨279, true, (194363/1000000)⟩, ⟨38, true, (13193/125000)⟩, ⟨578, true, (156311/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [12, 101, 19, 52, 34, 51, 77], ⟨346, true, (75413/500000)⟩⟩, ⟨.polynomial 28, [16, 42, 29, 101, 36, 98, 72], ⟨47, true, (26759/200000)⟩⟩, ⟨.polynomial 29, [117, 93, 101, 50, 32, 20, 85], ⟨146, true, (169379/1000000)⟩⟩, ⟨.polynomial 84, [14, 104, 25, 53, 106, 59, 65], ⟨689, true, (18823/100000)⟩⟩, ⟨.polynomial 32, [108, 94, 26, 100, 107, 58, 78], ⟨379, true, (34807/250000)⟩⟩, ⟨.polynomial 85, [21, 51, 44], ⟨37, true, (343403/1000000)⟩⟩, ⟨.polynomial 39, [58, 114, 8], ⟨235, true, (369533/1000000)⟩⟩, ⟨.polynomial 86, [8, 7, 3], ⟨289, true, (91289/200000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (91289/200000)⟩, ⟨235, true, (369533/1000000)⟩, ⟨37, true, (343403/1000000)⟩, ⟨379, true, (34807/250000)⟩, ⟨689, true, (18823/100000)⟩, ⟨146, true, (169379/1000000)⟩, ⟨47, true, (26759/200000)⟩, ⟨346, true, (75413/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [108, 105, 16], ⟨145, true, (279739/1000000)⟩⟩, ⟨.polynomial 45, [17, 102, 47], ⟨156, true, (20021/62500)⟩⟩, ⟨.polynomial 47, [42, 94], ⟨28, true, (5791/40000)⟩⟩, ⟨.polynomial 88, [28, 64], ⟨59, true, (65607/500000)⟩⟩, ⟨.polynomial 89, [38, 55], ⟨234, true, (73513/500000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (720261/1000000)⟩⟩, ⟨.polynomial 52, [23], ⟨135, false, (4339/5000)⟩⟩, ⟨.polynomial 52, [48], ⟨345, false, (297869/1000000)⟩⟩]
def state17 : List Endpoint := [⟨345, false, (297869/1000000)⟩, ⟨135, false, (4339/5000)⟩, ⟨134, false, (720261/1000000)⟩, ⟨234, true, (73513/500000)⟩, ⟨59, true, (65607/500000)⟩, ⟨28, true, (5791/40000)⟩, ⟨156, true, (20021/62500)⟩, ⟨145, true, (279739/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨345, false, (297869/1000000)⟩, ⟨135, false, (4339/5000)⟩, ⟨134, false, (720261/1000000)⟩, ⟨234, true, (73513/500000)⟩, ⟨59, true, (65607/500000)⟩, ⟨28, true, (5791/40000)⟩, ⟨156, true, (20021/62500)⟩, ⟨289, true, (91289/200000)⟩, ⟨235, true, (369533/1000000)⟩, ⟨37, true, (343403/1000000)⟩, ⟨379, true, (34807/250000)⟩, ⟨689, true, (18823/100000)⟩, ⟨146, true, (169379/1000000)⟩, ⟨47, true, (26759/200000)⟩, ⟨346, true, (75413/500000)⟩, ⟨269, true, (159669/1000000)⟩, ⟨268, true, (54273/500000)⟩, ⟨356, true, (155739/1000000)⟩, ⟨126, true, (31583/250000)⟩, ⟨69, true, (23959/125000)⟩, ⟨279, true, (194363/1000000)⟩, ⟨38, true, (13193/125000)⟩, ⟨578, true, (156311/1000000)⟩, ⟨345, true, (661/5000)⟩, ⟨248, true, (149977/1000000)⟩, ⟨358, true, (143359/1000000)⟩, ⟨15, true, (1479/12500)⟩, ⟨36, true, (1097/10000)⟩, ⟨489, true, (158783/500000)⟩, ⟨149, true, (12177/40000)⟩, ⟨139, true, (21821/62500)⟩, ⟨138, true, (149677/500000)⟩, ⟨247, true, (152957/500000)⟩, ⟨237, true, (12643/40000)⟩, ⟨18, true, (313997/1000000)⟩, ⟨56, true, (158711/500000)⟩, ⟨48, true, (16231/50000)⟩, ⟨25, true, (8941/25000)⟩, ⟨135, true, (702131/1000000)⟩, ⟨249, true, (704787/1000000)⟩, ⟨58, true, (722083/1000000)⟩, ⟨35, true, (702131/1000000)⟩, ⟨367, true, (102281/1000000)⟩, ⟨137, true, (21303/62500)⟩, ⟨378, true, (35667/250000)⟩, ⟨17, true, (689/5000)⟩, ⟨78, true, (352033/1000000)⟩, ⟨67, true, (65711/500000)⟩, ⟨27, true, (4291/25000)⟩, ⟨56, false, (561621/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨45, false, (34153345553021/50200000000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (40775437349/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 32, 35, 36, 37, 38, 40, 42, 44, 45, 46, 47, 49, 50, 51, 52, 55, 56, 58, 60, 61, 62, 63, 69, 75, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [69, 86, 92, 48, 5, 63], ⟨78, false, (620709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 87, 93, 49, 42, 9], ⟨357, true, (144441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 16, 95, 29, 47, 45, 78], ⟨167, true, (139053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 20, 38, 30, 94, 33, 77], ⟨169, true, (185759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 2, 96, 13, 30, 42], ⟨157, true, (93997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [55, 47, 52, 32, 45, 30, 27], ⟨568, true, (9597/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 86, 25, 33, 42, 88, 34], ⟨468, true, (148661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [73, 87, 26, 34, 53, 51, 77], ⟨678, true, (66757/500000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (66757/500000)⟩, ⟨468, true, (148661/1000000)⟩, ⟨568, true, (9597/40000)⟩, ⟨157, true, (93997/1000000)⟩, ⟨169, true, (185759/1000000)⟩, ⟨167, true, (139053/1000000)⟩, ⟨357, true, (144441/1000000)⟩, ⟨78, false, (620709/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 87, 100, 21, 99, 37, 82], ⟨179, true, (1219/10000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [58, 82, 56, 101, 45, 87, 2], ⟨478, true, (140571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [59, 83, 57, 102, 50, 4], ⟨578, true, (1593/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [74, 5, 101, 46, 74], ⟨56, false, (54357/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 4, 102, 59, 108, 45, 101], ⟨236, true, (126423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 25, 31, 101, 102, 95, 44], ⟨368, true, (57791/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [72, 85, 30, 32, 46, 90, 4], ⟨467, true, (3121/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [73, 86, 31, 33, 54, 44, 43], ⟨469, true, (88101/250000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (88101/250000)⟩, ⟨467, true, (3121/25000)⟩, ⟨368, true, (57791/500000)⟩, ⟨236, true, (126423/1000000)⟩, ⟨56, false, (54357/100000)⟩, ⟨578, true, (1593/10000)⟩, ⟨478, true, (140571/1000000)⟩, ⟨179, true, (1219/10000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [74, 87, 32, 34, 36, 7, 86], ⟨679, true, (54249/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [74, 28, 32, 33, 112, 51, 108], ⟨16, true, (66629/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 24, 99, 35, 114, 55, 113], ⟨26, true, (1517/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 25, 100, 36, 20], ⟨156, false, (619061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 15, 63, 18, 116, 57, 115], ⟨27, true, (196943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [76, 16, 97, 100, 114, 56, 3], ⟨67, true, (68671/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [77, 17, 98, 101, 58, 62, 56], ⟨78, true, (192081/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [75, 93, 98, 13, 47, 83], ⟨247, false, (108807/200000)⟩⟩]
def state20 : List Endpoint := [⟨247, false, (108807/200000)⟩, ⟨78, true, (192081/500000)⟩, ⟨67, true, (68671/500000)⟩, ⟨27, true, (196943/1000000)⟩, ⟨156, false, (619061/1000000)⟩, ⟨26, true, (1517/12500)⟩, ⟨16, true, (66629/500000)⟩, ⟨679, true, (54249/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, false, (108807/200000)⟩, ⟨78, true, (192081/500000)⟩, ⟨67, true, (68671/500000)⟩, ⟨27, true, (196943/1000000)⟩, ⟨156, false, (619061/1000000)⟩, ⟨26, true, (1517/12500)⟩, ⟨16, true, (66629/500000)⟩, ⟨679, true, (54249/500000)⟩, ⟨469, true, (88101/250000)⟩, ⟨467, true, (3121/25000)⟩, ⟨368, true, (57791/500000)⟩, ⟨236, true, (126423/1000000)⟩, ⟨56, false, (54357/100000)⟩, ⟨578, true, (1593/10000)⟩, ⟨478, true, (140571/1000000)⟩, ⟨179, true, (1219/10000)⟩, ⟨678, true, (66757/500000)⟩, ⟨468, true, (148661/1000000)⟩, ⟨568, true, (9597/40000)⟩, ⟨157, true, (93997/1000000)⟩, ⟨169, true, (185759/1000000)⟩, ⟨167, true, (139053/1000000)⟩, ⟨357, true, (144441/1000000)⟩, ⟨78, false, (620709/1000000)⟩, ⟨345, false, (297869/1000000)⟩, ⟨135, false, (4339/5000)⟩, ⟨134, false, (720261/1000000)⟩, ⟨234, true, (73513/500000)⟩, ⟨59, true, (65607/500000)⟩, ⟨28, true, (5791/40000)⟩, ⟨156, true, (20021/62500)⟩, ⟨289, true, (91289/200000)⟩, ⟨379, true, (34807/250000)⟩, ⟨346, true, (75413/500000)⟩, ⟨356, true, (155739/1000000)⟩, ⟨38, true, (13193/125000)⟩, ⟨345, true, (661/5000)⟩, ⟨358, true, (143359/1000000)⟩, ⟨139, true, (21821/62500)⟩, ⟨138, true, (149677/500000)⟩, ⟨135, true, (702131/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (59027162794471/251000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 38, 41, 45, 47, 49, 54, 55, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 59, 64, 14, 33, 10, 69], ⟨367, true, (107047/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [5, 22, 63, 20, 38, 40, 11], ⟨378, true, (37357/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 61, 63, 15, 42, 41, 40], ⟨137, true, (365127/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 62, 64, 16, 33, 63, 23], ⟨167, true, (2901/20000)⟩⟩, ⟨.polynomial 54, [3, 66], ⟨35, true, (706897/1000000)⟩⟩, ⟨.polynomial 55, [67, 21], ⟨58, true, (183341/250000)⟩⟩, ⟨.polynomial 56, [79, 13], ⟨249, true, (177087/250000)⟩⟩, ⟨.polynomial 57, [6, 69], ⟨135, true, (706897/1000000)⟩⟩]
def state21 : List Endpoint := [⟨135, true, (706897/1000000)⟩, ⟨249, true, (177087/250000)⟩, ⟨58, true, (183341/250000)⟩, ⟨35, true, (706897/1000000)⟩, ⟨167, true, (2901/20000)⟩, ⟨137, true, (365127/1000000)⟩, ⟨378, true, (37357/250000)⟩, ⟨367, true, (107047/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 58, [13, 90, 85], ⟨24, true, (1921/6250)⟩⟩, ⟨.polynomial 0, [12, 90, 84], ⟨25, true, (382943/1000000)⟩⟩, ⟨.polynomial 59, [92, 89, 27], ⟨48, true, (334661/1000000)⟩⟩, ⟨.polynomial 60, [92, 13, 73], ⟨56, true, (161671/500000)⟩⟩, ⟨.polynomial 61, [18, 91, 72], ⟨18, true, (159629/500000)⟩⟩, ⟨.polynomial 62, [24, 89, 47], ⟨235, true, (187581/500000)⟩⟩, ⟨.polynomial 63, [25, 87, 13], ⟨237, true, (32647/100000)⟩⟩, ⟨.polynomial 65, [92, 88, 24], ⟨247, true, (7771/25000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (7771/25000)⟩, ⟨237, true, (32647/100000)⟩, ⟨235, true, (187581/500000)⟩, ⟨18, true, (159629/500000)⟩, ⟨56, true, (161671/500000)⟩, ⟨48, true, (334661/1000000)⟩, ⟨25, true, (382943/1000000)⟩, ⟨24, true, (1921/6250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 2, [91, 90, 35], ⟨125, true, (105541/250000)⟩⟩, ⟨.polynomial 66, [39, 49, 78], ⟨359, true, (376669/1000000)⟩⟩, ⟨.polynomial 67, [88, 28, 78], ⟨138, true, (150791/500000)⟩⟩, ⟨.polynomial 68, [89, 88, 39], ⟨139, true, (371759/1000000)⟩⟩, ⟨.polynomial 69, [85, 84, 35], ⟨149, true, (3079/10000)⟩⟩, ⟨.polynomial 70, [35, 85, 80], ⟨489, true, (326571/1000000)⟩⟩, ⟨.polynomial 71, [41, 84, 18], ⟨156, true, (332047/1000000)⟩⟩, ⟨.polynomial 72, [85, 84, 30], ⟨569, true, (147249/500000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (147249/500000)⟩, ⟨156, true, (332047/1000000)⟩, ⟨489, true, (326571/1000000)⟩, ⟨149, true, (3079/10000)⟩, ⟨139, true, (371759/1000000)⟩, ⟨138, true, (150791/500000)⟩, ⟨359, true, (376669/1000000)⟩, ⟨125, true, (105541/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 4, [19, 103, 59, 12, 78], ⟨36, true, (5697/50000)⟩⟩, ⟨.polynomial 6, [19, 105, 53, 12, 78], ⟨15, true, (125607/1000000)⟩⟩, ⟨.polynomial 10, [62, 7, 97, 18, 52], ⟨358, true, (36657/250000)⟩⟩, ⟨.polynomial 11, [54, 5, 20, 98, 74], ⟨248, true, (8009/50000)⟩⟩, ⟨.polynomial 74, [100, 6, 99, 7, 75], ⟨148, true, (3822/15625)⟩⟩, ⟨.polynomial 12, [24, 104, 110, 15, 87], ⟨357, true, (72921/500000)⟩⟩, ⟨.polynomial 14, [25, 97, 113, 3, 84], ⟨345, true, (134021/1000000)⟩⟩, ⟨.polynomial 75, [5, 1, 112, 23, 88], ⟨157, true, (19181/200000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (19181/200000)⟩, ⟨345, true, (134021/1000000)⟩, ⟨357, true, (72921/500000)⟩, ⟨148, true, (3822/15625)⟩, ⟨248, true, (8009/50000)⟩, ⟨358, true, (36657/250000)⟩, ⟨15, true, (125607/1000000)⟩, ⟨36, true, (5697/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 90, [27, 94, 113, 66, 44], ⟨357, true, (147589/1000000)⟩⟩, ⟨.polynomial 76, [114, 51, 27, 95, 45], ⟨578, true, (166521/1000000)⟩⟩, ⟨.polynomial 77, [63, 7, 28, 112, 84], ⟨38, true, (109557/1000000)⟩⟩, ⟨.polynomial 78, [28, 94, 66, 99, 78], ⟨279, true, (25437/125000)⟩⟩, ⟨.polynomial 79, [99, 11, 16, 24, 18, 42, 61], ⟨69, true, (26071/125000)⟩⟩, ⟨.polynomial 80, [20, 116, 14, 66, 113, 24, 91], ⟨126, true, (66757/500000)⟩⟩, ⟨.polynomial 81, [100, 3, 37, 32, 5, 117, 61], ⟨356, true, (165003/1000000)⟩⟩, ⟨.polynomial 82, [106, 50, 12, 116, 110, 115, 63], ⟨268, true, (114287/1000000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (114287/1000000)⟩, ⟨356, true, (165003/1000000)⟩, ⟨126, true, (66757/500000)⟩, ⟨69, true, (26071/125000)⟩, ⟨279, true, (25437/125000)⟩, ⟨38, true, (109557/1000000)⟩, ⟨578, true, (166521/1000000)⟩, ⟨357, true, (147589/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨268, true, (114287/1000000)⟩, ⟨356, true, (165003/1000000)⟩, ⟨126, true, (66757/500000)⟩, ⟨69, true, (26071/125000)⟩, ⟨279, true, (25437/125000)⟩, ⟨38, true, (109557/1000000)⟩, ⟨578, true, (166521/1000000)⟩, ⟨357, true, (147589/1000000)⟩, ⟨157, true, (19181/200000)⟩, ⟨345, true, (134021/1000000)⟩, ⟨148, true, (3822/15625)⟩, ⟨248, true, (8009/50000)⟩, ⟨358, true, (36657/250000)⟩, ⟨15, true, (125607/1000000)⟩, ⟨36, true, (5697/50000)⟩, ⟨569, true, (147249/500000)⟩, ⟨156, true, (332047/1000000)⟩, ⟨489, true, (326571/1000000)⟩, ⟨149, true, (3079/10000)⟩, ⟨139, true, (371759/1000000)⟩, ⟨138, true, (150791/500000)⟩, ⟨247, true, (7771/25000)⟩, ⟨237, true, (32647/100000)⟩, ⟨235, true, (187581/500000)⟩, ⟨18, true, (159629/500000)⟩, ⟨56, true, (161671/500000)⟩, ⟨48, true, (334661/1000000)⟩, ⟨25, true, (382943/1000000)⟩, ⟨24, true, (1921/6250)⟩, ⟨135, true, (706897/1000000)⟩, ⟨249, true, (177087/250000)⟩, ⟨58, true, (183341/250000)⟩, ⟨35, true, (706897/1000000)⟩, ⟨167, true, (2901/20000)⟩, ⟨137, true, (365127/1000000)⟩, ⟨378, true, (37357/250000)⟩, ⟨367, true, (107047/1000000)⟩, ⟨247, false, (108807/200000)⟩, ⟨78, true, (192081/500000)⟩, ⟨67, true, (68671/500000)⟩, ⟨16, true, (66629/500000)⟩, ⟨469, true, (88101/250000)⟩, ⟨368, true, (57791/500000)⟩, ⟨236, true, (126423/1000000)⟩, ⟨56, false, (54357/100000)⟩, ⟨179, true, (1219/10000)⟩, ⟨568, true, (9597/40000)⟩, ⟨169, true, (185759/1000000)⟩, ⟨134, false, (720261/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 48, 50, 51, 52, 55, 58, 60, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [67, 84, 17, 81, 72, 0, 52], ⟨269, true, (32841/200000)⟩⟩, ⟨.polynomial 26, [12, 78, 18, 44, 31, 43, 57], ⟨346, true, (39377/250000)⟩⟩, ⟨.polynomial 29, [92, 70, 77, 42, 28, 18, 64], ⟨146, true, (11147/62500)⟩⟩, ⟨.polynomial 91, [95, 49, 26, 89, 30, 45, 68], ⟨268, true, (115761/1000000)⟩⟩, ⟨.polynomial 84, [14, 81, 24, 45, 83, 51, 52], ⟨689, true, (50781/250000)⟩⟩, ⟨.polynomial 32, [85, 72, 25, 77, 84, 50, 58], ⟨379, true, (140149/1000000)⟩⟩, ⟨.polynomial 85, [20, 45, 42], ⟨37, true, (358329/1000000)⟩⟩, ⟨.polynomial 92, [93, 10, 2], ⟨89, true, (126173/250000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (126173/250000)⟩, ⟨37, true, (358329/1000000)⟩, ⟨379, true, (140149/1000000)⟩, ⟨689, true, (50781/250000)⟩, ⟨268, true, (115761/1000000)⟩, ⟨146, true, (11147/62500)⟩, ⟨346, true, (39377/250000)⟩, ⟨269, true, (32841/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 86, [4, 7, 3], ⟨289, true, (48309/100000)⟩⟩, ⟨.polynomial 87, [85, 82, 17], ⟨145, true, (56381/200000)⟩⟩, ⟨.polynomial 45, [18, 80, 43], ⟨156, true, (66791/200000)⟩⟩, ⟨.polynomial 47, [39, 74], ⟨28, true, (146013/1000000)⟩⟩, ⟨.polynomial 88, [27, 56], ⟨59, true, (4313/31250)⟩⟩, ⟨.polynomial 89, [35, 50], ⟨234, true, (38213/250000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (143619/200000)⟩⟩, ⟨.polynomial 52, [24], ⟨135, false, (865979/1000000)⟩⟩]
def state27 : List Endpoint := [⟨135, false, (865979/1000000)⟩, ⟨134, false, (143619/200000)⟩, ⟨234, true, (38213/250000)⟩, ⟨59, true, (4313/31250)⟩, ⟨28, true, (146013/1000000)⟩, ⟨156, true, (66791/200000)⟩, ⟨145, true, (56381/200000)⟩, ⟨289, true, (48309/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [45], ⟨345, false, (293103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 18, 42, 31, 104, 36, 88], ⟨169, true, (39167/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 25, 106, 11, 31, 47], ⟨157, true, (19231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 26, 107, 12, 106, 38, 90], ⟨179, true, (122577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [69, 56, 59, 34, 51, 32, 26], ⟨568, true, (125151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 98, 24, 35, 47, 100, 38], ⟨468, true, (152171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 99, 25, 36, 60, 57, 89], ⟨678, true, (139827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [67, 93, 62, 111, 55, 24], ⟨357, true, (74587/500000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (74587/500000)⟩, ⟨678, true, (139827/1000000)⟩, ⟨468, true, (152171/1000000)⟩, ⟨568, true, (125151/500000)⟩, ⟨179, true, (122577/1000000)⟩, ⟨157, true, (19231/200000)⟩, ⟨169, true, (39167/200000)⟩, ⟨345, false, (293103/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 94, 63, 112, 50, 99, 2], ⟨478, true, (144469/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [69, 95, 64, 113, 56, 4], ⟨578, true, (21037/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [88, 5, 112, 51, 88], ⟨56, false, (533193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [89, 1, 65, 115, 89], ⟨78, false, (615199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 114, 67, 120, 50, 113], ⟨236, true, (128293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [90, 24, 32, 115, 119, 104, 103], ⟨456, true, (153203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [90, 27, 32, 114, 115, 109, 50], ⟨368, true, (57913/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [88, 99, 27, 33, 52, 104, 6], ⟨467, true, (126469/1000000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (126469/1000000)⟩, ⟨368, true, (57913/500000)⟩, ⟨456, true, (153203/1000000)⟩, ⟨236, true, (128293/1000000)⟩, ⟨78, false, (615199/1000000)⟩, ⟨56, false, (533193/1000000)⟩, ⟨578, true, (21037/125000)⟩, ⟨478, true, (144469/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨467, true, (126469/1000000)⟩, ⟨368, true, (57913/500000)⟩, ⟨456, true, (153203/1000000)⟩, ⟨236, true, (128293/1000000)⟩, ⟨78, false, (615199/1000000)⟩, ⟨56, false, (533193/1000000)⟩, ⟨578, true, (21037/125000)⟩, ⟨478, true, (144469/1000000)⟩, ⟨357, true, (74587/500000)⟩, ⟨678, true, (139827/1000000)⟩, ⟨468, true, (152171/1000000)⟩, ⟨568, true, (125151/500000)⟩, ⟨179, true, (122577/1000000)⟩, ⟨157, true, (19231/200000)⟩, ⟨169, true, (39167/200000)⟩, ⟨345, false, (293103/1000000)⟩, ⟨135, false, (865979/1000000)⟩, ⟨134, false, (143619/200000)⟩, ⟨234, true, (38213/250000)⟩, ⟨59, true, (4313/31250)⟩, ⟨28, true, (146013/1000000)⟩, ⟨156, true, (66791/200000)⟩, ⟨289, true, (48309/100000)⟩, ⟨89, true, (126173/250000)⟩, ⟨379, true, (140149/1000000)⟩, ⟨689, true, (50781/250000)⟩, ⟨268, true, (115761/1000000)⟩, ⟨346, true, (39377/250000)⟩, ⟨269, true, (32841/200000)⟩, ⟨356, true, (165003/1000000)⟩, ⟨126, true, (66757/500000)⟩, ⟨279, true, (25437/125000)⟩, ⟨38, true, (109557/1000000)⟩, ⟨345, true, (134021/1000000)⟩, ⟨248, true, (8009/50000)⟩, ⟨358, true, (36657/250000)⟩, ⟨489, true, (326571/1000000)⟩, ⟨149, true, (3079/10000)⟩, ⟨139, true, (371759/1000000)⟩, ⟨138, true, (150791/500000)⟩, ⟨18, true, (159629/500000)⟩, ⟨56, true, (161671/500000)⟩, ⟨48, true, (334661/1000000)⟩, ⟨25, true, (382943/1000000)⟩, ⟨135, true, (706897/1000000)⟩, ⟨249, true, (177087/250000)⟩, ⟨58, true, (183341/250000)⟩, ⟨167, true, (2901/20000)⟩, ⟨137, true, (365127/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 34, 36, 37, 41, 43, 44, 49, 50, 51, 52, 56, 57, 58, 59, 61, 62, 63, 65, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [57, 68, 26, 30, 45, 37, 36], ⟨469, true, (356917/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [58, 69, 27, 31, 32, 13, 68], ⟨679, true, (1099/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 27, 30, 28, 93, 42, 89], ⟨16, true, (135387/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 24, 81, 32, 95, 46, 94], ⟨26, true, (124137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 25, 82, 33, 20], ⟨156, false, (75997/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 18, 53, 13, 97, 48, 96], ⟨27, true, (861/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 19, 79, 82, 95, 47, 3], ⟨67, true, (13869/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 20, 80, 83, 49, 53, 47], ⟨78, true, (391301/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (391301/1000000)⟩, ⟨67, true, (13869/100000)⟩, ⟨27, true, (861/4000)⟩, ⟨156, false, (75997/125000)⟩, ⟨26, true, (124137/1000000)⟩, ⟨16, true, (135387/1000000)⟩, ⟨679, true, (1099/10000)⟩, ⟨469, true, (356917/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [59, 75, 80, 15, 42, 67], ⟨247, false, (135563/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 76, 81, 16, 36, 10, 86], ⟨367, true, (108257/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [5, 57, 80, 23, 45, 49, 11], ⟨378, true, (151589/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 78, 80, 17, 55, 50, 49], ⟨137, true, (9333/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 79, 81, 18, 33, 80, 26], ⟨167, true, (18819/125000)⟩⟩, ⟨.polynomial 54, [3, 83], ⟨35, true, (708107/1000000)⟩⟩, ⟨.polynomial 55, [84, 23], ⟨58, true, (739677/1000000)⟩⟩, ⟨.polynomial 56, [96, 13], ⟨249, true, (2839/4000)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (2839/4000)⟩, ⟨58, true, (739677/1000000)⟩, ⟨35, true, (708107/1000000)⟩, ⟨167, true, (18819/125000)⟩, ⟨137, true, (9333/25000)⟩, ⟨378, true, (151589/1000000)⟩, ⟨367, true, (108257/1000000)⟩, ⟨247, false, (135563/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [6, 86], ⟨135, true, (708107/1000000)⟩⟩, ⟨.polynomial 58, [13, 106, 101], ⟨24, true, (310137/1000000)⟩⟩, ⟨.polynomial 0, [12, 106, 100], ⟨25, true, (321/800)⟩⟩, ⟨.polynomial 59, [108, 105, 29], ⟨48, true, (338171/1000000)⟩⟩, ⟨.polynomial 60, [108, 13, 90], ⟨56, true, (32469/100000)⟩⟩, ⟨.polynomial 61, [18, 107, 89], ⟨18, true, (321387/1000000)⟩⟩, ⟨.polynomial 62, [25, 105, 51], ⟨235, true, (48287/125000)⟩⟩, ⟨.polynomial 63, [26, 104, 13], ⟨237, true, (6591/20000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (6591/20000)⟩, ⟨235, true, (48287/125000)⟩, ⟨18, true, (321387/1000000)⟩, ⟨56, true, (32469/100000)⟩, ⟨48, true, (338171/1000000)⟩, ⟨25, true, (321/800)⟩, ⟨24, true, (310137/1000000)⟩, ⟨135, true, (708107/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 1, [108, 107, 26], ⟨245, true, (339203/1000000)⟩⟩, ⟨.polynomial 65, [109, 106, 25], ⟨247, true, (312469/1000000)⟩⟩, ⟨.polynomial 66, [34, 50, 95], ⟨359, true, (382323/1000000)⟩⟩, ⟨.polynomial 67, [105, 28, 95], ⟨138, true, (150913/500000)⟩⟩, ⟨.polynomial 68, [106, 105, 42], ⟨139, true, (76367/200000)⟩⟩, ⟨.polynomial 69, [102, 101, 41], ⟨149, true, (308577/1000000)⟩⟩, ⟨.polynomial 70, [37, 102, 97], ⟨489, true, (330469/1000000)⟩⟩, ⟨.polynomial 71, [44, 101, 18], ⟨156, true, (339707/1000000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (339707/1000000)⟩, ⟨489, true, (330469/1000000)⟩, ⟨149, true, (308577/1000000)⟩, ⟨139, true, (76367/200000)⟩, ⟨138, true, (150913/500000)⟩, ⟨359, true, (382323/1000000)⟩, ⟨247, true, (312469/1000000)⟩, ⟨245, true, (339203/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨156, true, (339707/1000000)⟩, ⟨489, true, (330469/1000000)⟩, ⟨149, true, (308577/1000000)⟩, ⟨139, true, (76367/200000)⟩, ⟨138, true, (150913/500000)⟩, ⟨359, true, (382323/1000000)⟩, ⟨247, true, (312469/1000000)⟩, ⟨245, true, (339203/1000000)⟩, ⟨237, true, (6591/20000)⟩, ⟨235, true, (48287/125000)⟩, ⟨18, true, (321387/1000000)⟩, ⟨56, true, (32469/100000)⟩, ⟨48, true, (338171/1000000)⟩, ⟨25, true, (321/800)⟩, ⟨24, true, (310137/1000000)⟩, ⟨135, true, (708107/1000000)⟩, ⟨249, true, (2839/4000)⟩, ⟨58, true, (739677/1000000)⟩, ⟨35, true, (708107/1000000)⟩, ⟨167, true, (18819/125000)⟩, ⟨137, true, (9333/25000)⟩, ⟨378, true, (151589/1000000)⟩, ⟨367, true, (108257/1000000)⟩, ⟨247, false, (135563/250000)⟩, ⟨78, true, (391301/1000000)⟩, ⟨16, true, (135387/1000000)⟩, ⟨679, true, (1099/10000)⟩, ⟨469, true, (356917/1000000)⟩, ⟨368, true, (57913/500000)⟩, ⟨236, true, (128293/1000000)⟩, ⟨78, false, (615199/1000000)⟩, ⟨56, false, (533193/1000000)⟩, ⟨357, true, (74587/500000)⟩, ⟨568, true, (125151/500000)⟩, ⟨179, true, (122577/1000000)⟩, ⟨169, true, (39167/200000)⟩, ⟨345, false, (293103/1000000)⟩, ⟨135, false, (865979/1000000)⟩, ⟨134, false, (143619/200000)⟩, ⟨234, true, (38213/250000)⟩, ⟨59, true, (4313/31250)⟩, ⟨28, true, (146013/1000000)⟩, ⟨289, true, (48309/100000)⟩, ⟨89, true, (126173/250000)⟩, ⟨356, true, (165003/1000000)⟩, ⟨38, true, (109557/1000000)⟩, ⟨345, true, (134021/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 33, 35, 36, 37, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 61, 64, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 72, [68, 67, 26], ⟨569, true, (2959/10000)⟩⟩, ⟨.polynomial 4, [19, 84, 46, 12, 61], ⟨36, true, (115717/1000000)⟩⟩, ⟨.polynomial 6, [19, 86, 42, 12, 61], ⟨15, true, (129089/1000000)⟩⟩, ⟨.polynomial 10, [49, 7, 79, 18, 41], ⟨358, true, (148037/1000000)⟩⟩, ⟨.polynomial 11, [43, 5, 20, 80, 57], ⟨248, true, (81939/500000)⟩⟩, ⟨.polynomial 74, [82, 6, 81, 7, 58], ⟨148, true, (49427/200000)⟩⟩, ⟨.polynomial 93, [93, 85, 91, 13, 70], ⟨457, true, (93267/1000000)⟩⟩, ⟨.polynomial 14, [25, 80, 94, 3, 67], ⟨345, true, (33679/250000)⟩⟩]
def state34 : List Endpoint := [⟨345, true, (33679/250000)⟩, ⟨457, true, (93267/1000000)⟩, ⟨148, true, (49427/200000)⟩, ⟨248, true, (81939/500000)⟩, ⟨358, true, (148037/1000000)⟩, ⟨15, true, (129089/1000000)⟩, ⟨36, true, (115717/1000000)⟩, ⟨569, true, (2959/10000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [5, 40, 93, 23, 71], ⟨157, true, (97103/1000000)⟩⟩, ⟨.polynomial 90, [27, 77, 94, 53, 40], ⟨357, true, (4759/31250)⟩⟩, ⟨.polynomial 76, [95, 43, 27, 78, 41], ⟨578, true, (172673/1000000)⟩⟩, ⟨.polynomial 77, [52, 7, 28, 93, 67], ⟨38, true, (110751/1000000)⟩⟩, ⟨.polynomial 78, [28, 77, 54, 82, 61], ⟨279, true, (52099/250000)⟩⟩, ⟨.polynomial 79, [82, 11, 16, 24, 18, 38, 50], ⟨69, true, (53841/250000)⟩⟩, ⟨.polynomial 81, [82, 2, 36, 31, 4, 97, 44], ⟨356, true, (6797/40000)⟩⟩, ⟨.polynomial 82, [88, 44, 11, 96, 91, 95, 51], ⟨268, true, (58593/500000)⟩⟩]
def state35 : List Endpoint := [⟨268, true, (58593/500000)⟩, ⟨356, true, (6797/40000)⟩, ⟨69, true, (53841/250000)⟩, ⟨279, true, (52099/250000)⟩, ⟨38, true, (110751/1000000)⟩, ⟨578, true, (172673/1000000)⟩, ⟨357, true, (4759/31250)⟩, ⟨157, true, (97103/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 83, [81, 97, 17, 94, 86, 0, 66], ⟨269, true, (33259/200000)⟩⟩, ⟨.polynomial 26, [12, 91, 18, 46, 33, 45, 71], ⟨346, true, (3191/20000)⟩⟩, ⟨.polynomial 94, [107, 18, 27, 43, 31, 93, 81], ⟨126, true, (138287/1000000)⟩⟩, ⟨.polynomial 29, [106, 85, 92, 44, 31, 19, 79], ⟨146, true, (182863/1000000)⟩⟩, ⟨.polynomial 91, [109, 53, 29, 103, 33, 48, 83], ⟨268, true, (120569/1000000)⟩⟩, ⟨.polynomial 84, [15, 95, 25, 48, 97, 56, 59], ⟨689, true, (103693/500000)⟩⟩, ⟨.polynomial 32, [99, 87, 26, 92, 98, 56, 73], ⟨379, true, (70149/500000)⟩⟩, ⟨.polynomial 33, [34, 88, 91, 66, 108, 1, 71], ⟨67, true, (69861/500000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (69861/500000)⟩, ⟨379, true, (70149/500000)⟩, ⟨689, true, (103693/500000)⟩, ⟨268, true, (120569/1000000)⟩, ⟨146, true, (182863/1000000)⟩, ⟨126, true, (138287/1000000)⟩, ⟨346, true, (3191/20000)⟩, ⟨269, true, (33259/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 85, [22, 0, 46], ⟨37, true, (22731/62500)⟩⟩, ⟨.polynomial 35, [110, 1, 93], ⟨56, true, (162861/500000)⟩⟩, ⟨.polynomial 95, [0, 86, 109], ⟨568, false, (457773/1000000)⟩⟩, ⟨.polynomial 92, [110, 13, 5], ⟨89, true, (2063/4000)⟩⟩, ⟨.polynomial 86, [7, 11, 6], ⟨289, true, (1977/4000)⟩⟩, ⟨.polynomial 87, [22, 100, 20], ⟨145, true, (28337/100000)⟩⟩, ⟨.polynomial 45, [21, 98, 49], ⟨156, true, (68131/200000)⟩⟩, ⟨.polynomial 47, [45, 92], ⟨28, true, (36833/250000)⟩⟩]
def state37 : List Endpoint := [⟨28, true, (36833/250000)⟩, ⟨156, true, (68131/200000)⟩, ⟨145, true, (28337/100000)⟩, ⟨289, true, (1977/4000)⟩, ⟨89, true, (2063/4000)⟩, ⟨568, false, (457773/1000000)⟩, ⟨56, true, (162861/500000)⟩, ⟨37, true, (22731/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 88, [31, 63], ⟨59, true, (5667/40000)⟩⟩, ⟨.polynomial 89, [41, 56], ⟨234, true, (38717/250000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (71663/100000)⟩⟩, ⟨.polynomial 52, [27], ⟨135, false, (216321/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [99, 21, 10, 34, 120, 39, 105], ⟨169, true, (12521/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [100, 27, 122, 12, 34, 52], ⟨157, true, (48781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [101, 28, 123, 13, 122, 41, 107], ⟨179, true, (61823/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [86, 61, 15, 37, 56, 35, 28], ⟨568, true, (127309/500000)⟩⟩]
def state38 : List Endpoint := [⟨568, true, (127309/500000)⟩, ⟨179, true, (61823/500000)⟩, ⟨157, true, (48781/500000)⟩, ⟨169, true, (12521/62500)⟩, ⟨135, false, (216321/250000)⟩, ⟨134, false, (71663/100000)⟩, ⟨234, true, (38717/250000)⟩, ⟨59, true, (5667/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨568, true, (127309/500000)⟩, ⟨179, true, (61823/500000)⟩, ⟨157, true, (48781/500000)⟩, ⟨169, true, (12521/62500)⟩, ⟨135, false, (216321/250000)⟩, ⟨134, false, (71663/100000)⟩, ⟨234, true, (38717/250000)⟩, ⟨59, true, (5667/40000)⟩, ⟨28, true, (36833/250000)⟩, ⟨156, true, (68131/200000)⟩, ⟨289, true, (1977/4000)⟩, ⟨89, true, (2063/4000)⟩, ⟨568, false, (457773/1000000)⟩, ⟨56, true, (162861/500000)⟩, ⟨67, true, (69861/500000)⟩, ⟨379, true, (70149/500000)⟩, ⟨689, true, (103693/500000)⟩, ⟨268, true, (120569/1000000)⟩, ⟨146, true, (182863/1000000)⟩, ⟨126, true, (138287/1000000)⟩, ⟨346, true, (3191/20000)⟩, ⟨269, true, (33259/200000)⟩, ⟨356, true, (6797/40000)⟩, ⟨69, true, (53841/250000)⟩, ⟨279, true, (52099/250000)⟩, ⟨345, true, (33679/250000)⟩, ⟨457, true, (93267/1000000)⟩, ⟨248, true, (81939/500000)⟩, ⟨358, true, (148037/1000000)⟩, ⟨36, true, (115717/1000000)⟩, ⟨489, true, (330469/1000000)⟩, ⟨149, true, (308577/1000000)⟩, ⟨139, true, (76367/200000)⟩, ⟨138, true, (150913/500000)⟩, ⟨247, true, (312469/1000000)⟩, ⟨237, true, (6591/20000)⟩, ⟨18, true, (321387/1000000)⟩, ⟨48, true, (338171/1000000)⟩, ⟨25, true, (321/800)⟩, ⟨135, true, (708107/1000000)⟩, ⟨249, true, (2839/4000)⟩, ⟨58, true, (739677/1000000)⟩, ⟨35, true, (708107/1000000)⟩, ⟨167, true, (18819/125000)⟩, ⟨137, true, (9333/25000)⟩, ⟨378, true, (151589/1000000)⟩, ⟨78, true, (391301/1000000)⟩, ⟨56, false, (533193/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 32, 33, 35, 36, 38, 41, 42, 43, 44, 46, 48, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 64, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 75, 23, 29, 37, 77, 30], ⟨468, true, (153609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [64, 76, 24, 30, 47, 46, 67], ⟨678, true, (141651/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [49, 71, 16, 88, 44, 24], ⟨357, true, (153147/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [50, 72, 17, 89, 40, 77, 2], ⟨478, true, (73167/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [51, 73, 18, 90, 45, 4], ⟨578, true, (6937/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 5, 89, 18, 66], ⟨56, false, (528877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [67, 1, 52, 92, 67], ⟨78, false, (61007/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 91, 21, 97, 42, 90], ⟨236, true, (6453/50000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (6453/50000)⟩, ⟨78, false, (61007/100000)⟩, ⟨56, false, (528877/1000000)⟩, ⟨578, true, (6937/40000)⟩, ⟨478, true, (73167/500000)⟩, ⟨357, true, (153147/1000000)⟩, ⟨678, true, (141651/1000000)⟩, ⟨468, true, (153609/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 24, 31, 92, 96, 82, 81], ⟨456, true, (77233/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 27, 28, 91, 92, 86, 42], ⟨368, true, (28963/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 77, 27, 29, 44, 82, 6], ⟨467, true, (127277/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 78, 28, 30, 51, 42, 41], ⟨469, true, (5599/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 79, 29, 31, 36, 13, 78], ⟨679, true, (110797/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [68, 29, 34, 30, 102, 49, 98], ⟨16, true, (136331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 23, 90, 36, 104, 52, 103], ⟨26, true, (12613/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 24, 91, 37, 19], ⟨156, false, (602359/1000000)⟩⟩]
def state40 : List Endpoint := [⟨156, false, (602359/1000000)⟩, ⟨26, true, (12613/100000)⟩, ⟨16, true, (136331/1000000)⟩, ⟨679, true, (110797/1000000)⟩, ⟨469, true, (5599/15625)⟩, ⟨467, true, (127277/1000000)⟩, ⟨368, true, (28963/250000)⟩, ⟨456, true, (77233/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 18, 60, 13, 106, 54, 105], ⟨27, true, (28249/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 19, 89, 43, 54, 58, 53], ⟨78, true, (394413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [68, 84, 89, 14, 45, 76], ⟨247, false, (270803/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [69, 85, 90, 15, 39, 9, 94], ⟨367, true, (108619/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 63, 89, 22, 48, 53, 10], ⟨378, true, (152609/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 87, 89, 16, 60, 54, 53], ⟨137, true, (188343/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [71, 88, 90, 17, 31, 89, 25], ⟨167, true, (3067/20000)⟩⟩, ⟨.polynomial 54, [3, 92], ⟨35, true, (708469/1000000)⟩⟩]
def state41 : List Endpoint := [⟨35, true, (708469/1000000)⟩, ⟨167, true, (3067/20000)⟩, ⟨137, true, (188343/500000)⟩, ⟨378, true, (152609/1000000)⟩, ⟨367, true, (108619/1000000)⟩, ⟨247, false, (270803/500000)⟩, ⟨78, true, (394413/1000000)⟩, ⟨27, true, (28249/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨35, true, (708469/1000000)⟩, ⟨167, true, (3067/20000)⟩, ⟨137, true, (188343/500000)⟩, ⟨378, true, (152609/1000000)⟩, ⟨367, true, (108619/1000000)⟩, ⟨247, false, (270803/500000)⟩, ⟨78, true, (394413/1000000)⟩, ⟨27, true, (28249/125000)⟩, ⟨26, true, (12613/100000)⟩, ⟨16, true, (136331/1000000)⟩, ⟨679, true, (110797/1000000)⟩, ⟨469, true, (5599/15625)⟩, ⟨467, true, (127277/1000000)⟩, ⟨368, true, (28963/250000)⟩, ⟨456, true, (77233/500000)⟩, ⟨236, true, (6453/50000)⟩, ⟨78, false, (61007/100000)⟩, ⟨56, false, (528877/1000000)⟩, ⟨578, true, (6937/40000)⟩, ⟨478, true, (73167/500000)⟩, ⟨357, true, (153147/1000000)⟩, ⟨678, true, (141651/1000000)⟩, ⟨468, true, (153609/1000000)⟩, ⟨568, true, (127309/500000)⟩, ⟨179, true, (61823/500000)⟩, ⟨157, true, (48781/500000)⟩, ⟨169, true, (12521/62500)⟩, ⟨135, false, (216321/250000)⟩, ⟨134, false, (71663/100000)⟩, ⟨234, true, (38717/250000)⟩, ⟨59, true, (5667/40000)⟩, ⟨28, true, (36833/250000)⟩, ⟨289, true, (1977/4000)⟩, ⟨89, true, (2063/4000)⟩, ⟨568, false, (457773/1000000)⟩, ⟨56, true, (162861/500000)⟩, ⟨379, true, (70149/500000)⟩, ⟨268, true, (120569/1000000)⟩, ⟨356, true, (6797/40000)⟩, ⟨345, true, (33679/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 41, 46, 49, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [61, 21], ⟨58, true, (741501/1000000)⟩⟩, ⟨.polynomial 56, [72, 11], ⟨249, true, (710647/1000000)⟩⟩, ⟨.polynomial 57, [6, 63], ⟨135, true, (708469/1000000)⟩⟩, ⟨.polynomial 58, [11, 82, 77], ⟨24, true, (31213/100000)⟩⟩, ⟨.polynomial 0, [11, 82, 76], ⟨25, true, (51499/125000)⟩⟩, ⟨.polynomial 59, [84, 81, 27], ⟨48, true, (339609/1000000)⟩⟩, ⟨.polynomial 61, [15, 82, 65], ⟨18, true, (322331/1000000)⟩⟩, ⟨.polynomial 62, [22, 80, 45], ⟨235, true, (78397/200000)⟩⟩]
def state42 : List Endpoint := [⟨235, true, (78397/200000)⟩, ⟨18, true, (322331/1000000)⟩, ⟨48, true, (339609/1000000)⟩, ⟨25, true, (51499/125000)⟩, ⟨24, true, (31213/100000)⟩, ⟨135, true, (708469/1000000)⟩, ⟨249, true, (710647/1000000)⟩, ⟨58, true, (741501/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [23, 79, 12], ⟨237, true, (330679/1000000)⟩⟩, ⟨.polynomial 1, [83, 82, 23], ⟨245, true, (170233/500000)⟩⟩, ⟨.polynomial 65, [84, 81, 22], ⟨247, true, (313277/1000000)⟩⟩, ⟨.polynomial 66, [31, 47, 71], ⟨359, true, (77289/200000)⟩⟩, ⟨.polynomial 67, [80, 25, 71], ⟨138, true, (75463/250000)⟩⟩, ⟨.polynomial 68, [81, 80, 39], ⟨139, true, (12073/31250)⟩⟩, ⟨.polynomial 69, [78, 77, 38], ⟨149, true, (154823/500000)⟩⟩, ⟨.polynomial 70, [34, 78, 73], ⟨489, true, (166167/500000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (166167/500000)⟩, ⟨149, true, (154823/500000)⟩, ⟨139, true, (12073/31250)⟩, ⟨138, true, (75463/250000)⟩, ⟨359, true, (77289/200000)⟩, ⟨247, true, (313277/1000000)⟩, ⟨245, true, (170233/500000)⟩, ⟨237, true, (330679/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 71, [41, 77, 17], ⟨156, true, (42989/125000)⟩⟩, ⟨.polynomial 72, [78, 77, 27], ⟨569, true, (296797/1000000)⟩⟩, ⟨.polynomial 96, [36, 78, 76], ⟨589, true, (14377/40000)⟩⟩, ⟨.polynomial 6, [18, 96, 49, 12, 71], ⟨15, true, (130777/1000000)⟩⟩, ⟨.polynomial 10, [59, 7, 89, 17, 48], ⟨358, true, (37171/250000)⟩⟩, ⟨.polynomial 11, [50, 5, 19, 90, 67], ⟨248, true, (82669/500000)⟩⟩, ⟨.polynomial 74, [92, 6, 91, 7, 68], ⟨148, true, (124221/500000)⟩⟩, ⟨.polynomial 93, [103, 95, 101, 13, 80], ⟨457, true, (93437/1000000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (93437/1000000)⟩, ⟨148, true, (124221/500000)⟩, ⟨248, true, (82669/500000)⟩, ⟨358, true, (37171/250000)⟩, ⟨15, true, (130777/1000000)⟩, ⟨589, true, (14377/40000)⟩, ⟨569, true, (296797/1000000)⟩, ⟨156, true, (42989/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 14, [24, 90, 104, 3, 77], ⟨345, true, (27003/200000)⟩⟩, ⟨.polynomial 75, [5, 45, 103, 22, 81], ⟨157, true, (49011/500000)⟩⟩, ⟨.polynomial 90, [26, 87, 104, 64, 43], ⟨357, true, (7723/50000)⟩⟩, ⟨.polynomial 76, [105, 50, 26, 88, 44], ⟨578, true, (175161/1000000)⟩⟩, ⟨.polynomial 97, [63, 41, 104, 66, 62], ⟨36, true, (58477/500000)⟩⟩, ⟨.polynomial 77, [60, 8, 28, 104, 78], ⟨38, true, (22263/200000)⟩⟩, ⟨.polynomial 78, [28, 88, 62, 93, 72], ⟨279, true, (105251/500000)⟩⟩, ⟨.polynomial 79, [93, 2, 17, 66, 19, 40, 58], ⟨69, true, (109443/500000)⟩⟩]
def state45 : List Endpoint := [⟨69, true, (109443/500000)⟩, ⟨279, true, (105251/500000)⟩, ⟨38, true, (22263/200000)⟩, ⟨36, true, (58477/500000)⟩, ⟨578, true, (175161/1000000)⟩, ⟨357, true, (7723/50000)⟩, ⟨157, true, (49011/500000)⟩, ⟨345, true, (27003/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [93, 2, 36, 31, 5, 108, 48], ⟨356, true, (86267/500000)⟩⟩, ⟨.polynomial 83, [91, 107, 17, 104, 96, 70, 76], ⟨269, true, (16791/100000)⟩⟩, ⟨.polynomial 26, [12, 101, 18, 49, 32, 47, 81], ⟨346, true, (20051/125000)⟩⟩, ⟨.polynomial 94, [117, 18, 27, 44, 30, 103, 91], ⟨126, true, (70587/500000)⟩⟩, ⟨.polynomial 29, [116, 95, 102, 45, 30, 19, 89], ⟨146, true, (3703/20000)⟩⟩, ⟨.polynomial 91, [119, 60, 29, 113, 32, 50, 93], ⟨268, true, (123063/1000000)⟩⟩, ⟨.polynomial 84, [15, 105, 25, 49, 107, 64, 66], ⟨689, true, (104587/500000)⟩⟩, ⟨.polynomial 32, [109, 97, 26, 102, 108, 63, 83], ⟨379, true, (70237/500000)⟩⟩]
def state46 : List Endpoint := [⟨379, true, (70237/500000)⟩, ⟨689, true, (104587/500000)⟩, ⟨268, true, (123063/1000000)⟩, ⟨146, true, (3703/20000)⟩, ⟨126, true, (70587/500000)⟩, ⟨346, true, (20051/125000)⟩, ⟨269, true, (16791/100000)⟩, ⟨356, true, (86267/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨379, true, (70237/500000)⟩, ⟨689, true, (104587/500000)⟩, ⟨268, true, (123063/1000000)⟩, ⟨146, true, (3703/20000)⟩, ⟨126, true, (70587/500000)⟩, ⟨346, true, (20051/125000)⟩, ⟨269, true, (16791/100000)⟩, ⟨356, true, (86267/500000)⟩, ⟨69, true, (109443/500000)⟩, ⟨279, true, (105251/500000)⟩, ⟨36, true, (58477/500000)⟩, ⟨578, true, (175161/1000000)⟩, ⟨357, true, (7723/50000)⟩, ⟨157, true, (49011/500000)⟩, ⟨345, true, (27003/200000)⟩, ⟨457, true, (93437/1000000)⟩, ⟨248, true, (82669/500000)⟩, ⟨358, true, (37171/250000)⟩, ⟨15, true, (130777/1000000)⟩, ⟨589, true, (14377/40000)⟩, ⟨569, true, (296797/1000000)⟩, ⟨489, true, (166167/500000)⟩, ⟨149, true, (154823/500000)⟩, ⟨139, true, (12073/31250)⟩, ⟨138, true, (75463/250000)⟩, ⟨247, true, (313277/1000000)⟩, ⟨245, true, (170233/500000)⟩, ⟨237, true, (330679/1000000)⟩, ⟨18, true, (322331/1000000)⟩, ⟨48, true, (339609/1000000)⟩, ⟨25, true, (51499/125000)⟩, ⟨24, true, (31213/100000)⟩, ⟨135, true, (708469/1000000)⟩, ⟨249, true, (710647/1000000)⟩, ⟨58, true, (741501/1000000)⟩, ⟨35, true, (708469/1000000)⟩, ⟨167, true, (3067/20000)⟩, ⟨137, true, (188343/500000)⟩, ⟨378, true, (152609/1000000)⟩, ⟨367, true, (108619/1000000)⟩, ⟨247, false, (270803/500000)⟩, ⟨78, true, (394413/1000000)⟩, ⟨27, true, (28249/125000)⟩, ⟨56, false, (528877/1000000)⟩, ⟨89, true, (2063/4000)⟩, ⟨56, true, (162861/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 57, 73, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [45, 64, 67, 44, 84, 1, 47], ⟨67, true, (141593/1000000)⟩⟩, ⟨.polynomial 98, [27, 2, 80, 22, 81, 20, 54], ⟨456, true, (3093/20000)⟩⟩, ⟨.polynomial 85, [12, 1, 41], ⟨37, true, (183583/500000)⟩⟩, ⟨.polynomial 35, [87, 2, 70], ⟨56, true, (327593/1000000)⟩⟩, ⟨.polynomial 95, [0, 63, 86], ⟨568, false, (227951/500000)⟩⟩, ⟨.polynomial 92, [87, 13, 6], ⟨89, true, (26053/50000)⟩⟩, ⟨.polynomial 99, [86, 85, 4], ⟨245, true, (6813/20000)⟩⟩, ⟨.polynomial 86, [9, 13, 8], ⟨289, true, (500147/1000000)⟩⟩]
def state47 : List Endpoint := [⟨289, true, (500147/1000000)⟩, ⟨245, true, (6813/20000)⟩, ⟨89, true, (26053/50000)⟩, ⟨568, false, (227951/500000)⟩, ⟨56, true, (327593/1000000)⟩, ⟨37, true, (183583/500000)⟩, ⟨456, true, (3093/20000)⟩, ⟨67, true, (141593/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [23, 78, 21], ⟨145, true, (284459/1000000)⟩⟩, ⟨.polynomial 45, [22, 76, 45], ⟨156, true, (86093/250000)⟩⟩, ⟨.polynomial 47, [41, 70], ⟨28, true, (148279/1000000)⟩⟩, ⟨.polynomial 88, [31, 54], ⟨59, true, (143357/1000000)⟩⟩, ⟨.polynomial 89, [39, 52], ⟨234, true, (155607/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (715541/1000000)⟩⟩, ⟨.polynomial 52, [28], ⟨135, false, (172997/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [78, 93, 99, 57, 101, 8], ⟨457, true, (46731/500000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (46731/500000)⟩, ⟨135, false, (172997/200000)⟩, ⟨134, false, (715541/1000000)⟩, ⟨234, true, (155607/1000000)⟩, ⟨59, true, (143357/1000000)⟩, ⟨28, true, (148279/1000000)⟩, ⟨156, true, (86093/250000)⟩, ⟨145, true, (284459/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 23, 12, 26, 99, 39, 84], ⟨169, true, (40527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [79, 29, 101, 14, 35, 49], ⟨157, true, (98217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 30, 102, 15, 101, 41, 86], ⟨179, true, (31031/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 58, 18, 29, 53, 36, 30], ⟨568, true, (128101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 93, 28, 30, 49, 95, 41], ⟨468, true, (154387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 94, 29, 31, 62, 59, 85], ⟨678, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 89, 21, 106, 57, 29], ⟨357, true, (154919/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 90, 22, 107, 52, 95, 2], ⟨478, true, (147159/1000000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (147159/1000000)⟩, ⟨357, true, (154919/1000000)⟩, ⟨678, true, (142517/1000000)⟩, ⟨468, true, (154387/1000000)⟩, ⟨568, true, (128101/500000)⟩, ⟨179, true, (31031/250000)⟩, ⟨157, true, (98217/1000000)⟩, ⟨169, true, (40527/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 91, 23, 108, 58, 4], ⟨578, true, (2193/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [84, 5, 107, 21, 84], ⟨56, false, (527293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [85, 1, 67, 110, 85], ⟨78, false, (121611/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 109, 26, 115, 54, 108], ⟨236, true, (16169/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [86, 29, 36, 110, 114, 100, 99], ⟨456, true, (38749/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 32, 33, 109, 110, 104, 53], ⟨368, true, (23171/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [84, 95, 32, 34, 55, 100, 6], ⟨467, true, (127703/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [85, 96, 33, 35, 64, 53, 52], ⟨469, true, (179801/500000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (179801/500000)⟩, ⟨467, true, (127703/1000000)⟩, ⟨368, true, (23171/200000)⟩, ⟨456, true, (38749/250000)⟩, ⟨236, true, (16169/125000)⟩, ⟨78, false, (121611/200000)⟩, ⟨56, false, (527293/1000000)⟩, ⟨578, true, (2193/12500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨469, true, (179801/500000)⟩, ⟨467, true, (127703/1000000)⟩, ⟨368, true, (23171/200000)⟩, ⟨456, true, (38749/250000)⟩, ⟨236, true, (16169/125000)⟩, ⟨78, false, (121611/200000)⟩, ⟨56, false, (527293/1000000)⟩, ⟨578, true, (2193/12500)⟩, ⟨478, true, (147159/1000000)⟩, ⟨357, true, (154919/1000000)⟩, ⟨678, true, (142517/1000000)⟩, ⟨468, true, (154387/1000000)⟩, ⟨568, true, (128101/500000)⟩, ⟨179, true, (31031/250000)⟩, ⟨157, true, (98217/1000000)⟩, ⟨169, true, (40527/200000)⟩, ⟨457, true, (46731/500000)⟩, ⟨135, false, (172997/200000)⟩, ⟨134, false, (715541/1000000)⟩, ⟨234, true, (155607/1000000)⟩, ⟨59, true, (143357/1000000)⟩, ⟨28, true, (148279/1000000)⟩, ⟨156, true, (86093/250000)⟩, ⟨289, true, (500147/1000000)⟩, ⟨89, true, (26053/50000)⟩, ⟨568, false, (227951/500000)⟩, ⟨56, true, (327593/1000000)⟩, ⟨379, true, (70237/500000)⟩, ⟨689, true, (104587/500000)⟩, ⟨268, true, (123063/1000000)⟩, ⟨126, true, (70587/500000)⟩, ⟨346, true, (20051/125000)⟩, ⟨269, true, (16791/100000)⟩, ⟨356, true, (86267/500000)⟩, ⟨279, true, (105251/500000)⟩, ⟨345, true, (27003/200000)⟩, ⟨248, true, (82669/500000)⟩, ⟨358, true, (37171/250000)⟩, ⟨139, true, (12073/31250)⟩, ⟨138, true, (75463/250000)⟩, ⟨18, true, (322331/1000000)⟩, ⟨48, true, (339609/1000000)⟩, ⟨25, true, (51499/125000)⟩, ⟨135, true, (708469/1000000)⟩, ⟨58, true, (741501/1000000)⟩, ⟨167, true, (3067/20000)⟩, ⟨137, true, (188343/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 32, 33, 34, 36, 37, 38, 39, 41, 46, 48, 49, 55, 56, 60, 61, 62, 64, 66, 68, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [55, 66, 29, 30, 34, 13, 65], ⟨679, true, (22241/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [55, 29, 33, 30, 88, 41, 84], ⟨16, true, (34233/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 24, 76, 35, 90, 44, 89], ⟨26, true, (1989/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 25, 77, 36, 20], ⟨156, false, (599451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 18, 50, 13, 92, 46, 91], ⟨27, true, (46383/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 19, 76, 21, 46, 49, 45], ⟨78, true, (98903/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [55, 71, 76, 14, 42, 63], ⟨247, false, (541351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 72, 77, 15, 38, 9, 80], ⟨367, true, (108769/1000000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (108769/1000000)⟩, ⟨247, false, (541351/1000000)⟩, ⟨78, true, (98903/250000)⟩, ⟨27, true, (46383/200000)⟩, ⟨156, false, (599451/1000000)⟩, ⟨26, true, (1989/15625)⟩, ⟨16, true, (34233/250000)⟩, ⟨679, true, (22241/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 53, 76, 22, 45, 47, 10], ⟨378, true, (153109/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 74, 76, 16, 52, 48, 47], ⟨137, true, (378129/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 75, 77, 17, 32, 76, 25], ⟨167, true, (154749/1000000)⟩⟩, ⟨.polynomial 54, [3, 79], ⟨35, true, (708619/1000000)⟩⟩, ⟨.polynomial 55, [80, 22], ⟨58, true, (742367/1000000)⟩⟩, ⟨.polynomial 56, [90, 12], ⟨249, true, (142211/200000)⟩⟩, ⟨.polynomial 57, [6, 82], ⟨135, true, (708619/1000000)⟩⟩, ⟨.polynomial 58, [12, 100, 95], ⟨24, true, (19581/62500)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (19581/62500)⟩, ⟨135, true, (708619/1000000)⟩, ⟨249, true, (142211/200000)⟩, ⟨58, true, (742367/1000000)⟩, ⟨35, true, (708619/1000000)⟩, ⟨167, true, (154749/1000000)⟩, ⟨137, true, (378129/1000000)⟩, ⟨378, true, (153109/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 0, [11, 100, 94], ⟨25, true, (83583/200000)⟩⟩, ⟨.polynomial 59, [102, 99, 28], ⟨48, true, (340387/1000000)⟩⟩, ⟨.polynomial 61, [16, 100, 84], ⟨18, true, (80733/250000)⟩⟩, ⟨.polynomial 62, [23, 98, 52], ⟨235, true, (197443/500000)⟩⟩, ⟨.polynomial 63, [24, 97, 12], ⟨237, true, (331121/1000000)⟩⟩, ⟨.polynomial 1, [101, 100, 24], ⟨245, true, (85249/250000)⟩⟩, ⟨.polynomial 65, [102, 99, 23], ⟨247, true, (313703/1000000)⟩⟩, ⟨.polynomial 66, [32, 50, 90], ⟨359, true, (388393/1000000)⟩⟩]
def state53 : List Endpoint := [⟨359, true, (388393/1000000)⟩, ⟨247, true, (313703/1000000)⟩, ⟨245, true, (85249/250000)⟩, ⟨237, true, (331121/1000000)⟩, ⟨235, true, (197443/500000)⟩, ⟨18, true, (80733/250000)⟩, ⟨48, true, (340387/1000000)⟩, ⟨25, true, (83583/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [98, 26, 90], ⟨138, true, (60371/200000)⟩⟩, ⟨.polynomial 68, [99, 98, 40], ⟨139, true, (77727/200000)⟩⟩, ⟨.polynomial 69, [97, 96, 39], ⟨149, true, (77531/250000)⟩⟩, ⟨.polynomial 70, [35, 97, 92], ⟨489, true, (333159/1000000)⟩⟩, ⟨.polynomial 71, [42, 96, 17], ⟨156, true, (172983/500000)⟩⟩, ⟨.polynomial 72, [97, 96, 28], ⟨569, true, (59441/200000)⟩⟩, ⟨.polynomial 96, [37, 97, 95], ⟨589, true, (2259/6250)⟩⟩, ⟨.polynomial 6, [18, 114, 51, 12, 90], ⟨15, true, (65793/500000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (65793/500000)⟩, ⟨589, true, (2259/6250)⟩, ⟨569, true, (59441/200000)⟩, ⟨156, true, (172983/500000)⟩, ⟨489, true, (333159/1000000)⟩, ⟨149, true, (77531/250000)⟩, ⟨139, true, (77727/200000)⟩, ⟨138, true, (60371/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨15, true, (65793/500000)⟩, ⟨589, true, (2259/6250)⟩, ⟨569, true, (59441/200000)⟩, ⟨156, true, (172983/500000)⟩, ⟨489, true, (333159/1000000)⟩, ⟨149, true, (77531/250000)⟩, ⟨139, true, (77727/200000)⟩, ⟨138, true, (60371/200000)⟩, ⟨359, true, (388393/1000000)⟩, ⟨247, true, (313703/1000000)⟩, ⟨245, true, (85249/250000)⟩, ⟨237, true, (331121/1000000)⟩, ⟨235, true, (197443/500000)⟩, ⟨48, true, (340387/1000000)⟩, ⟨25, true, (83583/200000)⟩, ⟨24, true, (19581/62500)⟩, ⟨135, true, (708619/1000000)⟩, ⟨249, true, (142211/200000)⟩, ⟨58, true, (742367/1000000)⟩, ⟨35, true, (708619/1000000)⟩, ⟨167, true, (154749/1000000)⟩, ⟨137, true, (378129/1000000)⟩, ⟨378, true, (153109/1000000)⟩, ⟨367, true, (108769/1000000)⟩, ⟨247, false, (541351/1000000)⟩, ⟨78, true, (98903/250000)⟩, ⟨27, true, (46383/200000)⟩, ⟨469, true, (179801/500000)⟩, ⟨368, true, (23171/200000)⟩, ⟨236, true, (16169/125000)⟩, ⟨78, false, (121611/200000)⟩, ⟨56, false, (527293/1000000)⟩, ⟨357, true, (154919/1000000)⟩, ⟨568, true, (128101/500000)⟩, ⟨179, true, (31031/250000)⟩, ⟨169, true, (40527/200000)⟩, ⟨135, false, (172997/200000)⟩, ⟨134, false, (715541/1000000)⟩, ⟨234, true, (155607/1000000)⟩, ⟨28, true, (148279/1000000)⟩, ⟨289, true, (500147/1000000)⟩, ⟨89, true, (26053/50000)⟩, ⟨568, false, (227951/500000)⟩, ⟨56, true, (327593/1000000)⟩, ⟨268, true, (123063/1000000)⟩, ⟨356, true, (86267/500000)⟩, ⟨345, true, (27003/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 34, 36, 37, 38, 41, 44, 45, 47, 49, 50, 51, 53, 55, 56, 57, 58, 61, 65, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 10, [46, 7, 75, 16, 37], ⟨358, true, (149057/1000000)⟩⟩, ⟨.polynomial 11, [39, 5, 18, 76, 54], ⟨248, true, (82959/500000)⟩⟩, ⟨.polynomial 74, [78, 6, 77, 7, 55], ⟨148, true, (249021/1000000)⟩⟩, ⟨.polynomial 93, [89, 81, 87, 13, 67], ⟨457, true, (93509/1000000)⟩⟩, ⟨.polynomial 14, [23, 76, 90, 3, 64], ⟨345, true, (135181/1000000)⟩⟩, ⟨.polynomial 75, [5, 37, 89, 21, 68], ⟨157, true, (19689/200000)⟩⟩, ⟨.polynomial 90, [25, 74, 90, 51, 37], ⟨357, true, (155411/1000000)⟩⟩, ⟨.polynomial 76, [91, 40, 25, 75, 38], ⟨578, true, (4403/25000)⟩⟩]
def state55 : List Endpoint := [⟨578, true, (4403/25000)⟩, ⟨357, true, (155411/1000000)⟩, ⟨157, true, (19689/200000)⟩, ⟨345, true, (135181/1000000)⟩, ⟨457, true, (93509/1000000)⟩, ⟨148, true, (249021/1000000)⟩, ⟨248, true, (82959/500000)⟩, ⟨358, true, (149057/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 97, [51, 36, 90, 53, 50], ⟨36, true, (29611/250000)⟩⟩, ⟨.polynomial 100, [52, 75, 91, 12, 51], ⟨16, true, (687/5000)⟩⟩, ⟨.polynomial 77, [49, 9, 28, 91, 66], ⟨38, true, (55827/500000)⟩⟩, ⟨.polynomial 78, [28, 76, 51, 81, 60], ⟨279, true, (52901/250000)⟩⟩, ⟨.polynomial 79, [81, 3, 18, 55, 20, 2, 48], ⟨69, true, (13851/62500)⟩⟩, ⟨.polynomial 81, [81, 2, 36, 31, 6, 95, 43], ⟨356, true, (173641/1000000)⟩⟩, ⟨.polynomial 83, [79, 94, 18, 91, 84, 58, 64], ⟨269, true, (16893/100000)⟩⟩, ⟨.polynomial 26, [13, 88, 19, 44, 32, 43, 69], ⟨346, true, (160759/1000000)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (160759/1000000)⟩, ⟨269, true, (16893/100000)⟩, ⟨356, true, (173641/1000000)⟩, ⟨69, true, (13851/62500)⟩, ⟨279, true, (52901/250000)⟩, ⟨38, true, (55827/500000)⟩, ⟨16, true, (687/5000)⟩, ⟨36, true, (29611/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 94, [104, 19, 28, 6, 30, 90, 79], ⟨126, true, (142953/1000000)⟩⟩, ⟨.polynomial 29, [103, 83, 89, 7, 30, 20, 77], ⟨146, true, (93183/500000)⟩⟩, ⟨.polynomial 91, [106, 51, 30, 100, 32, 46, 81], ⟨268, true, (124323/1000000)⟩⟩, ⟨.polynomial 84, [16, 92, 26, 46, 94, 54, 56], ⟨689, true, (105201/500000)⟩⟩, ⟨.polynomial 32, [96, 85, 27, 90, 95, 54, 71], ⟨379, true, (17569/125000)⟩⟩, ⟨.polynomial 33, [64, 86, 89, 62, 105, 1, 69], ⟨67, true, (71363/500000)⟩⟩, ⟨.polynomial 98, [32, 2, 101, 26, 102, 23, 76], ⟨456, true, (38889/250000)⟩⟩, ⟨.polynomial 85, [14, 1, 46], ⟨37, true, (369939/1000000)⟩⟩]
def state57 : List Endpoint := [⟨37, true, (369939/1000000)⟩, ⟨456, true, (38889/250000)⟩, ⟨67, true, (71363/500000)⟩, ⟨379, true, (17569/125000)⟩, ⟨689, true, (105201/500000)⟩, ⟨268, true, (124323/1000000)⟩, ⟨146, true, (93183/500000)⟩, ⟨126, true, (142953/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 35, [108, 2, 92], ⟨56, true, (164363/500000)⟩⟩, ⟨.polynomial 95, [0, 85, 107], ⟨568, false, (454769/1000000)⟩⟩, ⟨.polynomial 37, [16, 108, 92], ⟨18, true, (1617/5000)⟩⟩, ⟨.polynomial 92, [109, 14, 7], ⟨89, true, (262509/500000)⟩⟩, ⟨.polynomial 99, [108, 107, 5], ⟨245, true, (85389/250000)⟩⟩, ⟨.polynomial 86, [10, 14, 9], ⟨289, true, (100731/200000)⟩⟩, ⟨.polynomial 87, [26, 101, 24], ⟨145, true, (142477/500000)⟩⟩, ⟨.polynomial 45, [25, 99, 51], ⟨156, true, (173097/500000)⟩⟩]
def state58 : List Endpoint := [⟨156, true, (173097/500000)⟩, ⟨145, true, (142477/500000)⟩, ⟨289, true, (100731/200000)⟩, ⟨245, true, (85389/250000)⟩, ⟨89, true, (262509/500000)⟩, ⟨18, true, (1617/5000)⟩, ⟨568, false, (454769/1000000)⟩, ⟨56, true, (164363/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 47, [47, 93], ⟨28, true, (148833/1000000)⟩⟩, ⟨.polynomial 88, [35, 64], ⟨59, true, (72007/500000)⟩⟩, ⟨.polynomial 89, [45, 58], ⟨234, true, (77949/500000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (357523/500000)⟩⟩, ⟨.polynomial 52, [31], ⟨135, false, (864819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 115, 121, 63, 123, 8], ⟨457, true, (5849/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 24, 13, 29, 121, 44, 107], ⟨169, true, (50969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [102, 32, 123, 15, 39, 55], ⟨157, true, (98519/1000000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (98519/1000000)⟩, ⟨169, true, (50969/250000)⟩, ⟨457, true, (5849/62500)⟩, ⟨135, false, (864819/1000000)⟩, ⟨134, false, (357523/500000)⟩, ⟨234, true, (77949/500000)⟩, ⟨59, true, (72007/500000)⟩, ⟨28, true, (148833/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨157, true, (98519/1000000)⟩, ⟨169, true, (50969/250000)⟩, ⟨457, true, (5849/62500)⟩, ⟨135, false, (864819/1000000)⟩, ⟨134, false, (357523/500000)⟩, ⟨234, true, (77949/500000)⟩, ⟨59, true, (72007/500000)⟩, ⟨28, true, (148833/1000000)⟩, ⟨156, true, (173097/500000)⟩, ⟨289, true, (100731/200000)⟩, ⟨245, true, (85389/250000)⟩, ⟨89, true, (262509/500000)⟩, ⟨18, true, (1617/5000)⟩, ⟨568, false, (454769/1000000)⟩, ⟨56, true, (164363/500000)⟩, ⟨37, true, (369939/1000000)⟩, ⟨67, true, (71363/500000)⟩, ⟨379, true, (17569/125000)⟩, ⟨689, true, (105201/500000)⟩, ⟨268, true, (124323/1000000)⟩, ⟨146, true, (93183/500000)⟩, ⟨126, true, (142953/1000000)⟩, ⟨346, true, (160759/1000000)⟩, ⟨269, true, (16893/100000)⟩, ⟨356, true, (173641/1000000)⟩, ⟨69, true, (13851/62500)⟩, ⟨279, true, (52901/250000)⟩, ⟨36, true, (29611/250000)⟩, ⟨578, true, (4403/25000)⟩, ⟨357, true, (155411/1000000)⟩, ⟨345, true, (135181/1000000)⟩, ⟨248, true, (82959/500000)⟩, ⟨358, true, (149057/1000000)⟩, ⟨489, true, (333159/1000000)⟩, ⟨149, true, (77531/250000)⟩, ⟨139, true, (77727/200000)⟩, ⟨138, true, (60371/200000)⟩, ⟨247, true, (313703/1000000)⟩, ⟨237, true, (331121/1000000)⟩, ⟨48, true, (340387/1000000)⟩, ⟨25, true, (83583/200000)⟩, ⟨135, true, (708619/1000000)⟩, ⟨249, true, (142211/200000)⟩, ⟨58, true, (742367/1000000)⟩, ⟨35, true, (708619/1000000)⟩, ⟨167, true, (154749/1000000)⟩, ⟨137, true, (378129/1000000)⟩, ⟨378, true, (153109/1000000)⟩, ⟨367, true, (108769/1000000)⟩, ⟨78, true, (98903/250000)⟩, ⟨56, false, (527293/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (107079066893/126002000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 38, 39, 44, 45, 46, 47, 49, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 29, 88, 15, 87, 35, 73], ⟨179, true, (7773/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 49, 17, 28, 44, 33, 29], ⟨568, true, (10279/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 79, 27, 29, 41, 81, 35], ⟨468, true, (77511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [69, 80, 28, 30, 52, 50, 72], ⟨678, true, (71491/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [54, 76, 20, 92, 48, 28], ⟨357, true, (77803/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [55, 77, 21, 93, 44, 81, 2], ⟨478, true, (147571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [56, 78, 22, 94, 49, 4], ⟨578, true, (2754/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [71, 5, 93, 21, 71], ⟨56, false, (13163/25000)⟩⟩]
def state60 : List Endpoint := [⟨56, false, (13163/25000)⟩, ⟨578, true, (2754/15625)⟩, ⟨478, true, (147571/1000000)⟩, ⟨357, true, (77803/500000)⟩, ⟨678, true, (71491/500000)⟩, ⟨468, true, (77511/500000)⟩, ⟨568, true, (10279/40000)⟩, ⟨179, true, (7773/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [72, 1, 57, 96, 72], ⟨78, false, (607239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 95, 25, 101, 47, 94], ⟨236, true, (32367/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 30, 31, 94, 95, 89, 46], ⟨368, true, (7241/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 81, 30, 32, 48, 86, 5], ⟨467, true, (127943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [71, 82, 31, 33, 54, 46, 45], ⟨469, true, (360183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [72, 83, 32, 34, 39, 12, 82], ⟨679, true, (111417/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 32, 37, 33, 105, 26, 101], ⟨16, true, (27481/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 23, 93, 39, 107, 55, 106], ⟨26, true, (6397/50000)⟩⟩]
def state61 : List Endpoint := [⟨26, true, (6397/50000)⟩, ⟨16, true, (27481/200000)⟩, ⟨679, true, (111417/1000000)⟩, ⟨469, true, (360183/1000000)⟩, ⟨467, true, (127943/1000000)⟩, ⟨368, true, (7241/62500)⟩, ⟨236, true, (32367/250000)⟩, ⟨78, false, (607239/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [19, 24, 94, 40, 19], ⟨156, false, (299089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 17, 63, 12, 109, 57, 108], ⟨27, true, (29383/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [74, 18, 93, 20, 57, 61, 30], ⟨78, true, (99151/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [72, 88, 93, 13, 50, 80], ⟨247, false, (433/800)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 89, 94, 14, 42, 9, 97], ⟨367, true, (108831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 66, 93, 21, 53, 57, 10], ⟨378, true, (76681/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 91, 93, 15, 63, 58, 57], ⟨137, true, (189419/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [75, 92, 94, 16, 31, 93, 24], ⟨167, true, (155441/1000000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (155441/1000000)⟩, ⟨137, true, (189419/500000)⟩, ⟨378, true, (76681/500000)⟩, ⟨367, true, (108831/1000000)⟩, ⟨247, false, (433/800)⟩, ⟨78, true, (99151/250000)⟩, ⟨27, true, (29383/125000)⟩, ⟨156, false, (299089/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨167, true, (155441/1000000)⟩, ⟨137, true, (189419/500000)⟩, ⟨378, true, (76681/500000)⟩, ⟨367, true, (108831/1000000)⟩, ⟨247, false, (433/800)⟩, ⟨78, true, (99151/250000)⟩, ⟨27, true, (29383/125000)⟩, ⟨26, true, (6397/50000)⟩, ⟨16, true, (27481/200000)⟩, ⟨679, true, (111417/1000000)⟩, ⟨469, true, (360183/1000000)⟩, ⟨467, true, (127943/1000000)⟩, ⟨368, true, (7241/62500)⟩, ⟨236, true, (32367/250000)⟩, ⟨78, false, (607239/1000000)⟩, ⟨56, false, (13163/25000)⟩, ⟨578, true, (2754/15625)⟩, ⟨478, true, (147571/1000000)⟩, ⟨357, true, (77803/500000)⟩, ⟨678, true, (71491/500000)⟩, ⟨468, true, (77511/500000)⟩, ⟨568, true, (10279/40000)⟩, ⟨179, true, (7773/62500)⟩, ⟨157, true, (98519/1000000)⟩, ⟨169, true, (50969/250000)⟩, ⟨457, true, (5849/62500)⟩, ⟨135, false, (864819/1000000)⟩, ⟨134, false, (357523/500000)⟩, ⟨234, true, (77949/500000)⟩, ⟨59, true, (72007/500000)⟩, ⟨28, true, (148833/1000000)⟩, ⟨289, true, (100731/200000)⟩, ⟨245, true, (85389/250000)⟩, ⟨89, true, (262509/500000)⟩, ⟨568, false, (454769/1000000)⟩, ⟨56, true, (164363/500000)⟩, ⟨379, true, (17569/125000)⟩, ⟨268, true, (124323/1000000)⟩, ⟨356, true, (173641/1000000)⟩, ⟨345, true, (135181/1000000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 41, 43, 48, 54, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 54, [3, 59], ⟨35, true, (708681/1000000)⟩⟩, ⟨.polynomial 55, [60, 20], ⟨58, true, (46427/62500)⟩⟩, ⟨.polynomial 56, [70, 11], ⟨249, true, (711267/1000000)⟩⟩, ⟨.polynomial 57, [6, 62], ⟨135, true, (708681/1000000)⟩⟩, ⟨.polynomial 58, [11, 80, 75], ⟨24, true, (15697/50000)⟩⟩, ⟨.polynomial 0, [11, 80, 74], ⟨25, true, (52633/125000)⟩⟩, ⟨.polynomial 59, [82, 79, 26], ⟨48, true, (170511/500000)⟩⟩, ⟨.polynomial 61, [15, 80, 64], ⟨18, true, (64681/200000)⟩⟩]
def state63 : List Endpoint := [⟨18, true, (64681/200000)⟩, ⟨48, true, (170511/500000)⟩, ⟨25, true, (52633/125000)⟩, ⟨24, true, (15697/50000)⟩, ⟨135, true, (708681/1000000)⟩, ⟨249, true, (711267/1000000)⟩, ⟨58, true, (46427/62500)⟩, ⟨35, true, (708681/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 62, [21, 78, 46], ⟨235, true, (396109/1000000)⟩⟩, ⟨.polynomial 63, [22, 77, 12], ⟨237, true, (331299/1000000)⟩⟩, ⟨.polynomial 65, [81, 78, 21], ⟨247, true, (313943/1000000)⟩⟩, ⟨.polynomial 66, [29, 47, 69], ⟨359, true, (194579/500000)⟩⟩, ⟨.polynomial 67, [77, 24, 69], ⟨138, true, (9433/31250)⟩⟩, ⟨.polynomial 68, [78, 77, 37], ⟨139, true, (97469/250000)⟩⟩, ⟨.polynomial 69, [76, 75, 36], ⟨149, true, (9699/31250)⟩⟩, ⟨.polynomial 70, [32, 76, 71], ⟨489, true, (333571/1000000)⟩⟩]
def state64 : List Endpoint := [⟨489, true, (333571/1000000)⟩, ⟨149, true, (9699/31250)⟩, ⟨139, true, (97469/250000)⟩, ⟨138, true, (9433/31250)⟩, ⟨359, true, (194579/500000)⟩, ⟨247, true, (313943/1000000)⟩, ⟨237, true, (331299/1000000)⟩, ⟨235, true, (396109/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 71, [39, 75, 16], ⟨156, true, (4337/12500)⟩⟩, ⟨.polynomial 72, [76, 75, 26], ⟨569, true, (297417/1000000)⟩⟩, ⟨.polynomial 96, [34, 76, 74], ⟨589, true, (22641/62500)⟩⟩, ⟨.polynomial 6, [17, 93, 48, 11, 69], ⟨15, true, (26391/200000)⟩⟩, ⟨.polynomial 10, [59, 7, 86, 16, 47], ⟨358, true, (74619/500000)⟩⟩, ⟨.polynomial 11, [49, 5, 18, 87, 66], ⟨248, true, (41543/250000)⟩⟩, ⟨.polynomial 74, [89, 6, 88, 7, 67], ⟨148, true, (24931/100000)⟩⟩, ⟨.polynomial 14, [22, 86, 100, 2, 74], ⟨345, true, (135261/1000000)⟩⟩]
def state65 : List Endpoint := [⟨345, true, (135261/1000000)⟩, ⟨148, true, (24931/100000)⟩, ⟨248, true, (41543/250000)⟩, ⟨358, true, (74619/500000)⟩, ⟨15, true, (26391/200000)⟩, ⟨589, true, (22641/62500)⟩, ⟨569, true, (297417/1000000)⟩, ⟨156, true, (4337/12500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 75, [4, 42, 99, 20, 78], ⟨157, true, (4931/50000)⟩⟩, ⟨.polynomial 90, [24, 84, 100, 63, 40], ⟨357, true, (31169/200000)⟩⟩, ⟨.polynomial 76, [101, 47, 24, 85, 41], ⟨578, true, (176597/1000000)⟩⟩, ⟨.polynomial 97, [62, 39, 100, 65, 61], ⟨36, true, (23851/200000)⟩⟩, ⟨.polynomial 100, [63, 85, 101, 11, 62], ⟨16, true, (138177/1000000)⟩⟩, ⟨.polynomial 77, [59, 8, 27, 101, 77], ⟨38, true, (111841/1000000)⟩⟩, ⟨.polynomial 78, [27, 86, 61, 91, 71], ⟨279, true, (106127/500000)⟩⟩, ⟨.polynomial 79, [91, 3, 17, 66, 19, 2, 57], ⟨69, true, (223197/1000000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (223197/1000000)⟩, ⟨279, true, (106127/500000)⟩, ⟨38, true, (111841/1000000)⟩, ⟨16, true, (138177/1000000)⟩, ⟨36, true, (23851/200000)⟩, ⟨578, true, (176597/1000000)⟩, ⟨357, true, (31169/200000)⟩, ⟨157, true, (4931/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 81, [91, 2, 35, 30, 6, 105, 46], ⟨356, true, (174129/1000000)⟩⟩, ⟨.polynomial 83, [89, 104, 17, 101, 94, 70, 75], ⟨269, true, (33889/200000)⟩⟩, ⟨.polynomial 26, [12, 98, 18, 47, 31, 46, 80], ⟨346, true, (160919/1000000)⟩⟩, ⟨.polynomial 94, [114, 18, 26, 6, 29, 100, 89], ⟨126, true, (2249/15625)⟩⟩, ⟨.polynomial 91, [115, 57, 27, 109, 30, 48, 90], ⟨268, true, (124951/1000000)⟩⟩, ⟨.polynomial 84, [14, 101, 24, 47, 103, 61, 64], ⟨689, true, (13187/62500)⟩⟩, ⟨.polynomial 32, [105, 94, 25, 99, 104, 60, 81], ⟨379, true, (140591/1000000)⟩⟩, ⟨.polynomial 33, [74, 95, 98, 72, 114, 1, 79], ⟨67, true, (35873/250000)⟩⟩]
def state67 : List Endpoint := [⟨67, true, (35873/250000)⟩, ⟨379, true, (140591/1000000)⟩, ⟨689, true, (13187/62500)⟩, ⟨268, true, (124951/1000000)⟩, ⟨126, true, (2249/15625)⟩, ⟨346, true, (160919/1000000)⟩, ⟨269, true, (33889/200000)⟩, ⟨356, true, (174129/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨67, true, (35873/250000)⟩, ⟨379, true, (140591/1000000)⟩, ⟨689, true, (13187/62500)⟩, ⟨268, true, (124951/1000000)⟩, ⟨126, true, (2249/15625)⟩, ⟨346, true, (160919/1000000)⟩, ⟨269, true, (33889/200000)⟩, ⟨356, true, (174129/1000000)⟩, ⟨69, true, (223197/1000000)⟩, ⟨279, true, (106127/500000)⟩, ⟨16, true, (138177/1000000)⟩, ⟨36, true, (23851/200000)⟩, ⟨578, true, (176597/1000000)⟩, ⟨357, true, (31169/200000)⟩, ⟨157, true, (4931/50000)⟩, ⟨345, true, (135261/1000000)⟩, ⟨248, true, (41543/250000)⟩, ⟨358, true, (74619/500000)⟩, ⟨15, true, (26391/200000)⟩, ⟨589, true, (22641/62500)⟩, ⟨569, true, (297417/1000000)⟩, ⟨489, true, (333571/1000000)⟩, ⟨149, true, (9699/31250)⟩, ⟨139, true, (97469/250000)⟩, ⟨138, true, (9433/31250)⟩, ⟨247, true, (313943/1000000)⟩, ⟨237, true, (331299/1000000)⟩, ⟨48, true, (170511/500000)⟩, ⟨25, true, (52633/125000)⟩, ⟨24, true, (15697/50000)⟩, ⟨135, true, (708681/1000000)⟩, ⟨249, true, (711267/1000000)⟩, ⟨58, true, (46427/62500)⟩, ⟨35, true, (708681/1000000)⟩, ⟨167, true, (155441/1000000)⟩, ⟨137, true, (189419/500000)⟩, ⟨378, true, (76681/500000)⟩, ⟨367, true, (108831/1000000)⟩, ⟨247, false, (433/800)⟩, ⟨78, true, (99151/250000)⟩, ⟨27, true, (29383/125000)⟩, ⟨368, true, (7241/62500)⟩, ⟨56, false, (13163/25000)⟩, ⟨457, true, (5849/62500)⟩, ⟨245, true, (85389/250000)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 52, 55, 65, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 98, [44, 2, 75, 21, 76, 19, 51], ⟨456, true, (3121/20000)⟩⟩, ⟨.polynomial 101, [60, 81, 14], ⟨37, false, (12553/20000)⟩⟩, ⟨.polynomial 85, [13, 2, 39], ⟨37, true, (185789/500000)⟩⟩, ⟨.polynomial 35, [83, 3, 67], ⟨56, true, (82373/250000)⟩⟩, ⟨.polynomial 95, [0, 60, 82], ⟨568, false, (454003/1000000)⟩⟩, ⟨.polynomial 37, [15, 83, 67], ⟨18, true, (324177/1000000)⟩⟩, ⟨.polynomial 92, [84, 14, 8], ⟨89, true, (527189/1000000)⟩⟩, ⟨.polynomial 99, [83, 82, 6], ⟨245, true, (6841/20000)⟩⟩]
def state68 : List Endpoint := [⟨245, true, (6841/20000)⟩, ⟨89, true, (527189/1000000)⟩, ⟨18, true, (324177/1000000)⟩, ⟨568, false, (454003/1000000)⟩, ⟨56, true, (82373/250000)⟩, ⟨37, true, (185789/500000)⟩, ⟨37, false, (12553/20000)⟩, ⟨456, true, (3121/20000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 86, [11, 14, 10], ⟨289, true, (126347/250000)⟩⟩, ⟨.polynomial 87, [52, 76, 23], ⟨145, true, (71301/250000)⟩⟩, ⟨.polynomial 45, [24, 74, 44], ⟨156, true, (347061/1000000)⟩⟩, ⟨.polynomial 47, [40, 68], ⟨28, true, (149139/1000000)⟩⟩, ⟨.polynomial 88, [32, 54], ⟨59, true, (144341/1000000)⟩⟩, ⟨.polynomial 89, [39, 51], ⟨234, true, (78007/500000)⟩⟩, ⟨.polynomial 51, [4], ⟨134, false, (178699/250000)⟩⟩, ⟨.polynomial 52, [30], ⟨135, false, (864739/1000000)⟩⟩]
def state69 : List Endpoint := [⟨135, false, (864739/1000000)⟩, ⟨134, false, (178699/250000)⟩, ⟨234, true, (78007/500000)⟩, ⟨59, true, (144341/1000000)⟩, ⟨28, true, (149139/1000000)⟩, ⟨156, true, (347061/1000000)⟩, ⟨145, true, (71301/250000)⟩, ⟨289, true, (126347/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [76, 90, 96, 56, 98, 8], ⟨457, true, (93651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 24, 13, 28, 96, 40, 82], ⟨169, true, (204601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 31, 98, 15, 36, 48], ⟨157, true, (3083/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 32, 99, 16, 98, 42, 84], ⟨179, true, (124499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [18, 57, 20, 31, 52, 37, 32], ⟨568, true, (128681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 90, 29, 32, 48, 92, 42], ⟨468, true, (155387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 91, 30, 33, 61, 58, 83], ⟨678, true, (5731/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 87, 23, 103, 56, 30], ⟨357, true, (38983/250000)⟩⟩]
def state70 : List Endpoint := [⟨357, true, (38983/250000)⟩, ⟨678, true, (5731/40000)⟩, ⟨468, true, (155387/1000000)⟩, ⟨568, true, (128681/500000)⟩, ⟨179, true, (124499/1000000)⟩, ⟨157, true, (3083/31250)⟩, ⟨169, true, (204601/1000000)⟩, ⟨457, true, (93651/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 88, 24, 104, 51, 92, 2], ⟨478, true, (147827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 89, 25, 105, 57, 4], ⟨578, true, (35333/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [82, 5, 104, 22, 82], ⟨56, false, (526133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [83, 1, 66, 107, 83], ⟨78, false, (60683/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 106, 28, 112, 54, 105], ⟨236, true, (1619/12500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [81, 91, 32, 33, 54, 96, 4], ⟨467, true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [82, 92, 33, 34, 61, 52, 51], ⟨469, true, (360481/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [83, 93, 34, 35, 40, 11, 92], ⟨679, true, (6971/62500)⟩⟩]
def state71 : List Endpoint := [⟨679, true, (6971/62500)⟩, ⟨469, true, (360481/1000000)⟩, ⟨467, true, (128083/1000000)⟩, ⟨236, true, (1619/12500)⟩, ⟨78, false, (60683/100000)⟩, ⟨56, false, (526133/1000000)⟩, ⟨578, true, (35333/200000)⟩, ⟨478, true, (147827/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨679, true, (6971/62500)⟩, ⟨469, true, (360481/1000000)⟩, ⟨467, true, (128083/1000000)⟩, ⟨236, true, (1619/12500)⟩, ⟨78, false, (60683/100000)⟩, ⟨56, false, (526133/1000000)⟩, ⟨578, true, (35333/200000)⟩, ⟨478, true, (147827/1000000)⟩, ⟨357, true, (38983/250000)⟩, ⟨678, true, (5731/40000)⟩, ⟨468, true, (155387/1000000)⟩, ⟨568, true, (128681/500000)⟩, ⟨179, true, (124499/1000000)⟩, ⟨157, true, (3083/31250)⟩, ⟨169, true, (204601/1000000)⟩, ⟨457, true, (93651/1000000)⟩, ⟨135, false, (864739/1000000)⟩, ⟨134, false, (178699/250000)⟩, ⟨234, true, (78007/500000)⟩, ⟨59, true, (144341/1000000)⟩, ⟨28, true, (149139/1000000)⟩, ⟨156, true, (347061/1000000)⟩, ⟨289, true, (126347/250000)⟩, ⟨245, true, (6841/20000)⟩, ⟨89, true, (527189/1000000)⟩, ⟨18, true, (324177/1000000)⟩, ⟨568, false, (454003/1000000)⟩, ⟨56, true, (82373/250000)⟩, ⟨379, true, (140591/1000000)⟩, ⟨268, true, (124951/1000000)⟩, ⟨346, true, (160919/1000000)⟩, ⟨356, true, (174129/1000000)⟩, ⟨345, true, (135261/1000000)⟩, ⟨248, true, (41543/250000)⟩, ⟨358, true, (74619/500000)⟩, ⟨139, true, (97469/250000)⟩, ⟨138, true, (9433/31250)⟩, ⟨48, true, (170511/500000)⟩, ⟨25, true, (52633/125000)⟩, ⟨135, true, (708681/1000000)⟩, ⟨58, true, (46427/62500)⟩, ⟨167, true, (155441/1000000)⟩, ⟨137, true, (189419/500000)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 33, 35, 37, 39, 47, 48, 49, 55, 56, 59, 60, 62, 64, 66, 67, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 21, 69, 31, 83, 38, 82], ⟨26, true, (64141/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [17, 22, 70, 32, 17], ⟨156, false, (59761/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 15, 44, 10, 85, 40, 84], ⟨27, true, (236723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [51, 16, 69, 18, 40, 43, 28], ⟨78, true, (99327/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [49, 64, 69, 11, 37, 57], ⟨247, false, (108241/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 65, 70, 12, 35, 48, 73], ⟨367, true, (54429/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 47, 69, 19, 40, 42, 49], ⟨378, true, (38371/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 67, 69, 13, 46, 43, 42], ⟨137, true, (23701/62500)⟩⟩]
def state72 : List Endpoint := [⟨137, true, (23701/62500)⟩, ⟨378, true, (38371/250000)⟩, ⟨367, true, (54429/500000)⟩, ⟨247, false, (108241/200000)⟩, ⟨78, true, (99327/250000)⟩, ⟨27, true, (236723/1000000)⟩, ⟨156, false, (59761/100000)⟩, ⟨26, true, (64141/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [52, 68, 70, 14, 29, 69, 22], ⟨167, true, (15581/100000)⟩⟩, ⟨.polynomial 54, [3, 72], ⟨35, true, (177177/250000)⟩⟩, ⟨.polynomial 55, [73, 19], ⟨58, true, (1189/1600)⟩⟩, ⟨.polynomial 56, [83, 11], ⟨249, true, (355693/500000)⟩⟩, ⟨.polynomial 57, [6, 75], ⟨135, true, (177177/250000)⟩⟩, ⟨.polynomial 58, [12, 93, 88], ⟨24, true, (157141/500000)⟩⟩, ⟨.polynomial 0, [11, 93, 87], ⟨25, true, (422723/1000000)⟩⟩, ⟨.polynomial 59, [95, 92, 25], ⟨48, true, (341387/1000000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (341387/1000000)⟩, ⟨25, true, (422723/1000000)⟩, ⟨24, true, (157141/500000)⟩, ⟨135, true, (177177/250000)⟩, ⟨249, true, (355693/500000)⟩, ⟨58, true, (1189/1600)⟩, ⟨35, true, (177177/250000)⟩, ⟨167, true, (15581/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 62, [19, 90, 47], ⟨235, true, (396649/1000000)⟩⟩, ⟨.polynomial 63, [20, 89, 11], ⟨237, true, (165689/500000)⟩⟩, ⟨.polynomial 65, [93, 90, 20], ⟨247, true, (314083/1000000)⟩⟩, ⟨.polynomial 66, [27, 47, 81], ⟨359, true, (389523/1000000)⟩⟩, ⟨.polynomial 68, [89, 88, 34], ⟨139, true, (390601/1000000)⟩⟩, ⟨.polynomial 69, [87, 86, 33], ⟨149, true, (310499/1000000)⟩⟩, ⟨.polynomial 70, [29, 87, 82], ⟨489, true, (333827/1000000)⟩⟩, ⟨.polynomial 71, [36, 86, 14], ⟨156, true, (173733/500000)⟩⟩]
def state74 : List Endpoint := [⟨156, true, (173733/500000)⟩, ⟨489, true, (333827/1000000)⟩, ⟨149, true, (310499/1000000)⟩, ⟨139, true, (390601/1000000)⟩, ⟨359, true, (389523/1000000)⟩, ⟨247, true, (314083/1000000)⟩, ⟨237, true, (165689/500000)⟩, ⟨235, true, (396649/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 72, [87, 86, 24], ⟨569, true, (4649/15625)⟩⟩, ⟨.polynomial 96, [31, 87, 85], ⟨589, true, (72533/200000)⟩⟩, ⟨.polynomial 6, [15, 104, 45, 51, 80], ⟨15, true, (66117/500000)⟩⟩, ⟨.polynomial 10, [59, 63, 97, 14, 44], ⟨358, true, (9333/62500)⟩⟩, ⟨.polynomial 11, [46, 5, 16, 98, 77], ⟨248, true, (83149/500000)⟩⟩, ⟨.polynomial 74, [100, 6, 99, 7, 78], ⟨148, true, (15593/62500)⟩⟩, ⟨.polynomial 14, [20, 97, 111, 2, 85], ⟨345, true, (1353/10000)⟩⟩, ⟨.polynomial 75, [4, 39, 110, 18, 89], ⟨157, true, (49361/500000)⟩⟩]
def state75 : List Endpoint := [⟨157, true, (49361/500000)⟩, ⟨345, true, (1353/10000)⟩, ⟨148, true, (15593/62500)⟩, ⟨248, true, (83149/500000)⟩, ⟨358, true, (9333/62500)⟩, ⟨15, true, (66117/500000)⟩, ⟨589, true, (72533/200000)⟩, ⟨569, true, (4649/15625)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 90, [22, 95, 111, 63, 37], ⟨357, true, (156051/1000000)⟩⟩, ⟨.polynomial 76, [112, 44, 22, 96, 38], ⟨578, true, (176847/1000000)⟩⟩, ⟨.polynomial 97, [61, 77, 111, 65, 60], ⟨36, true, (119751/1000000)⟩⟩, ⟨.polynomial 100, [62, 96, 112, 11, 61], ⟨16, true, (138671/1000000)⟩⟩, ⟨.polynomial 77, [56, 8, 25, 112, 88], ⟨38, true, (111947/1000000)⟩⟩, ⟨.polynomial 78, [25, 97, 59, 102, 82], ⟨279, true, (212577/1000000)⟩⟩, ⟨.polynomial 79, [102, 3, 17, 65, 18, 2, 54], ⟨69, true, (112087/500000)⟩⟩, ⟨.polynomial 81, [102, 2, 33, 28, 6, 116, 43], ⟨356, true, (174379/1000000)⟩⟩]
def state76 : List Endpoint := [⟨356, true, (174379/1000000)⟩, ⟨69, true, (112087/500000)⟩, ⟨279, true, (212577/1000000)⟩, ⟨38, true, (111947/1000000)⟩, ⟨16, true, (138671/1000000)⟩, ⟨36, true, (119751/1000000)⟩, ⟨578, true, (176847/1000000)⟩, ⟨357, true, (156051/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨356, true, (174379/1000000)⟩, ⟨69, true, (112087/500000)⟩, ⟨279, true, (212577/1000000)⟩, ⟨16, true, (138671/1000000)⟩, ⟨36, true, (119751/1000000)⟩, ⟨578, true, (176847/1000000)⟩, ⟨357, true, (156051/1000000)⟩, ⟨157, true, (49361/500000)⟩, ⟨345, true, (1353/10000)⟩, ⟨148, true, (15593/62500)⟩, ⟨248, true, (83149/500000)⟩, ⟨358, true, (9333/62500)⟩, ⟨15, true, (66117/500000)⟩, ⟨589, true, (72533/200000)⟩, ⟨569, true, (4649/15625)⟩, ⟨156, true, (173733/500000)⟩, ⟨489, true, (333827/1000000)⟩, ⟨149, true, (310499/1000000)⟩, ⟨139, true, (390601/1000000)⟩, ⟨247, true, (314083/1000000)⟩, ⟨237, true, (165689/500000)⟩, ⟨235, true, (396649/1000000)⟩, ⟨48, true, (341387/1000000)⟩, ⟨25, true, (422723/1000000)⟩, ⟨24, true, (157141/500000)⟩, ⟨135, true, (177177/250000)⟩, ⟨249, true, (355693/500000)⟩, ⟨58, true, (1189/1600)⟩, ⟨35, true, (177177/250000)⟩, ⟨167, true, (15581/100000)⟩, ⟨137, true, (23701/62500)⟩, ⟨378, true, (38371/250000)⟩, ⟨367, true, (54429/500000)⟩, ⟨247, false, (108241/200000)⟩, ⟨78, true, (99327/250000)⟩, ⟨27, true, (236723/1000000)⟩, ⟨469, true, (360481/1000000)⟩, ⟨236, true, (1619/12500)⟩, ⟨56, false, (526133/1000000)⟩, ⟨568, true, (128681/500000)⟩, ⟨179, true, (124499/1000000)⟩, ⟨169, true, (204601/1000000)⟩, ⟨457, true, (93651/1000000)⟩, ⟨134, false, (178699/250000)⟩, ⟨245, true, (6841/20000)⟩, ⟨89, true, (527189/1000000)⟩, ⟨56, true, (82373/250000)⟩, ⟨268, true, (124951/1000000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 41, 43, 45, 51, 52, 54, 55, 57, 63, 64, 67, 69, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 83, [65, 80, 16, 77, 70, 47, 52], ⟨269, true, (169717/1000000)⟩⟩, ⟨.polynomial 26, [11, 74, 17, 38, 27, 50, 57], ⟨346, true, (80503/500000)⟩⟩, ⟨.polynomial 94, [90, 17, 23, 5, 25, 76, 65], ⟨126, true, (72237/500000)⟩⟩, ⟨.polynomial 91, [91, 42, 24, 85, 26, 52, 66], ⟨268, true, (125269/1000000)⟩⟩, ⟨.polynomial 84, [13, 77, 52, 40, 79, 45, 47], ⟨689, true, (21131/100000)⟩⟩, ⟨.polynomial 32, [81, 70, 53, 75, 80, 45, 58], ⟨379, true, (140613/1000000)⟩⟩, ⟨.polynomial 33, [52, 71, 74, 51, 90, 1, 56], ⟨67, true, (14393/100000)⟩⟩, ⟨.polynomial 98, [51, 2, 86, 23, 87, 20, 63], ⟨456, true, (39091/250000)⟩⟩]
def state77 : List Endpoint := [⟨456, true, (39091/250000)⟩, ⟨67, true, (14393/100000)⟩, ⟨379, true, (140613/1000000)⟩, ⟨689, true, (21131/100000)⟩, ⟨268, true, (125269/1000000)⟩, ⟨126, true, (72237/500000)⟩, ⟨346, true, (80503/500000)⟩, ⟨269, true, (169717/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 101, [71, 92, 14], ⟨37, false, (156861/250000)⟩⟩, ⟨.polynomial 85, [13, 2, 41], ⟨37, true, (372539/1000000)⟩⟩, ⟨.polynomial 35, [94, 3, 78], ⟨56, true, (32993/100000)⟩⟩, ⟨.polynomial 95, [0, 71, 93], ⟨568, false, (90713/200000)⟩⟩, ⟨.polynomial 37, [15, 94, 78], ⟨18, true, (324671/1000000)⟩⟩, ⟨.polynomial 92, [95, 14, 8], ⟨89, true, (132121/250000)⟩⟩, ⟨.polynomial 99, [94, 93, 6], ⟨245, true, (85591/250000)⟩⟩, ⟨.polynomial 86, [11, 14, 10], ⟨289, true, (63287/125000)⟩⟩]
def state78 : List Endpoint := [⟨289, true, (63287/125000)⟩, ⟨245, true, (85591/250000)⟩, ⟨89, true, (132121/250000)⟩, ⟨18, true, (324671/1000000)⟩, ⟨568, false, (90713/200000)⟩, ⟨56, true, (32993/100000)⟩, ⟨37, true, (372539/1000000)⟩, ⟨37, false, (156861/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 87, [58, 87, 23], ⟨145, true, (285373/1000000)⟩⟩, ⟨.polynomial 45, [24, 85, 46], ⟨156, true, (86883/250000)⟩⟩, ⟨.polynomial 46, [23, 85, 83], ⟨589, true, (362847/1000000)⟩⟩, ⟨.polynomial 47, [43, 80], ⟨28, true, (149301/1000000)⟩⟩, ⟨.polynomial 88, [34, 58], ⟨59, true, (2258/15625)⟩⟩, ⟨.polynomial 89, [41, 54], ⟨234, true, (78033/500000)⟩⟩, ⟨.polynomial 51, [5], ⟨134, false, (714627/1000000)⟩⟩, ⟨.polynomial 52, [31], ⟨135, false, (8647/10000)⟩⟩]
def state79 : List Endpoint := [⟨135, false, (8647/10000)⟩, ⟨134, false, (714627/1000000)⟩, ⟨234, true, (78033/500000)⟩, ⟨59, true, (2258/15625)⟩, ⟨28, true, (149301/1000000)⟩, ⟨589, true, (362847/1000000)⟩, ⟨156, true, (86883/250000)⟩, ⟨145, true, (285373/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [88, 102, 108, 59, 110, 9], ⟨457, true, (93693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 25, 14, 29, 108, 43, 94], ⟨169, true, (205023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 32, 110, 16, 38, 51], ⟨157, true, (4937/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 33, 111, 17, 110, 45, 96], ⟨179, true, (3893/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 60, 21, 32, 55, 39, 33], ⟨568, true, (161/625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [91, 102, 30, 33, 51, 104, 45], ⟨468, true, (155609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [92, 103, 31, 34, 64, 61, 95], ⟨678, true, (71729/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [69, 99, 24, 115, 59, 31], ⟨357, true, (31219/200000)⟩⟩]
def state80 : List Endpoint := [⟨357, true, (31219/200000)⟩, ⟨678, true, (71729/500000)⟩, ⟨468, true, (155609/1000000)⟩, ⟨568, true, (161/625)⟩, ⟨179, true, (3893/31250)⟩, ⟨157, true, (4937/50000)⟩, ⟨169, true, (205023/1000000)⟩, ⟨457, true, (93693/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨357, true, (31219/200000)⟩, ⟨678, true, (71729/500000)⟩, ⟨468, true, (155609/1000000)⟩, ⟨568, true, (161/625)⟩, ⟨179, true, (3893/31250)⟩, ⟨157, true, (4937/50000)⟩, ⟨169, true, (205023/1000000)⟩, ⟨457, true, (93693/1000000)⟩, ⟨135, false, (8647/10000)⟩, ⟨134, false, (714627/1000000)⟩, ⟨234, true, (78033/500000)⟩, ⟨59, true, (2258/15625)⟩, ⟨28, true, (149301/1000000)⟩, ⟨589, true, (362847/1000000)⟩, ⟨156, true, (86883/250000)⟩, ⟨289, true, (63287/125000)⟩, ⟨89, true, (132121/250000)⟩, ⟨18, true, (324671/1000000)⟩, ⟨568, false, (90713/200000)⟩, ⟨56, true, (32993/100000)⟩, ⟨67, true, (14393/100000)⟩, ⟨379, true, (140613/1000000)⟩, ⟨268, true, (125269/1000000)⟩, ⟨126, true, (72237/500000)⟩, ⟨346, true, (80503/500000)⟩, ⟨356, true, (174379/1000000)⟩, ⟨279, true, (212577/1000000)⟩, ⟨345, true, (1353/10000)⟩, ⟨358, true, (9333/62500)⟩, ⟨489, true, (333827/1000000)⟩, ⟨149, true, (310499/1000000)⟩, ⟨139, true, (390601/1000000)⟩, ⟨247, true, (314083/1000000)⟩, ⟨237, true, (165689/500000)⟩, ⟨48, true, (341387/1000000)⟩, ⟨25, true, (422723/1000000)⟩, ⟨135, true, (177177/250000)⟩, ⟨249, true, (355693/500000)⟩, ⟨58, true, (1189/1600)⟩, ⟨167, true, (15581/100000)⟩, ⟨137, true, (23701/62500)⟩, ⟨78, true, (99327/250000)⟩, ⟨56, false, (526133/1000000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨145, false, (139335109/251000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 25, 26, 28, 29, 30, 32, 34, 40, 43, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 61, 62, 66, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [42, 62, 20, 78, 34, 66, 2], ⟨478, true, (36993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [43, 63, 21, 79, 39, 4], ⟨578, true, (176889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [57, 5, 78, 21, 57], ⟨56, false, (105179/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [58, 6, 79, 22, 57, 16], ⟨689, false, (83013/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [59, 2, 45, 82, 59], ⟨78, false, (303303/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 81, 25, 87, 38, 80], ⟨236, true, (64773/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [58, 66, 28, 29, 38, 71, 5], ⟨467, true, (128161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [59, 67, 29, 30, 44, 37, 36], ⟨469, true, (45081/125000)⟩⟩]
def state81 : List Endpoint := [⟨469, true, (45081/125000)⟩, ⟨467, true, (128161/1000000)⟩, ⟨236, true, (64773/500000)⟩, ⟨78, false, (303303/500000)⟩, ⟨689, false, (83013/200000)⟩, ⟨56, false, (105179/200000)⟩, ⟨578, true, (176889/1000000)⟩, ⟨478, true, (36993/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [60, 68, 30, 31, 34, 12, 67], ⟨679, true, (55799/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 23, 77, 34, 91, 44, 90], ⟨26, true, (64231/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [18, 24, 78, 35, 18], ⟨156, false, (597321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 16, 51, 11, 93, 46, 92], ⟨27, true, (297/1250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 17, 77, 19, 46, 50, 29], ⟨78, true, (99437/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [59, 72, 77, 12, 37, 57, 80], ⟨367, true, (54437/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 53, 76, 19, 42, 57, 58], ⟨378, true, (76773/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 74, 76, 13, 51, 58, 46], ⟨137, true, (189717/500000)⟩⟩]
def state82 : List Endpoint := [⟨137, true, (189717/500000)⟩, ⟨378, true, (76773/500000)⟩, ⟨367, true, (54437/500000)⟩, ⟨78, true, (99437/250000)⟩, ⟨27, true, (297/1250)⟩, ⟨156, false, (597321/1000000)⟩, ⟨26, true, (64231/500000)⟩, ⟨679, true, (55799/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 75, 77, 14, 30, 76, 22], ⟨167, true, (156017/1000000)⟩⟩, ⟨.polynomial 54, [3, 79], ⟨35, true, (177181/250000)⟩⟩, ⟨.polynomial 55, [80, 19], ⟨58, true, (185827/250000)⟩⟩, ⟨.polynomial 56, [90, 10], ⟨249, true, (88931/125000)⟩⟩, ⟨.polynomial 57, [6, 82], ⟨135, true, (177181/250000)⟩⟩, ⟨.polynomial 58, [11, 100, 95], ⟨24, true, (157231/500000)⟩⟩, ⟨.polynomial 0, [10, 100, 94], ⟨25, true, (1059/2500)⟩⟩, ⟨.polynomial 59, [102, 99, 25], ⟨48, true, (341609/1000000)⟩⟩]
def state83 : List Endpoint := [⟨48, true, (341609/1000000)⟩, ⟨25, true, (1059/2500)⟩, ⟨24, true, (157231/500000)⟩, ⟨135, true, (177181/250000)⟩, ⟨249, true, (88931/125000)⟩, ⟨58, true, (185827/250000)⟩, ⟨35, true, (177181/250000)⟩, ⟨167, true, (156017/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 62, [18, 97, 49], ⟨235, true, (15877/40000)⟩⟩, ⟨.polynomial 63, [19, 96, 11], ⟨237, true, (16571/50000)⟩⟩, ⟨.polynomial 65, [100, 97, 19], ⟨247, true, (314161/1000000)⟩⟩, ⟨.polynomial 66, [27, 48, 88], ⟨359, true, (97427/250000)⟩⟩, ⟨.polynomial 68, [96, 95, 34], ⟨139, true, (391023/1000000)⟩⟩, ⟨.polynomial 69, [94, 93, 33], ⟨149, true, (19411/62500)⟩⟩, ⟨.polynomial 70, [29, 94, 89], ⟨489, true, (83493/250000)⟩⟩, ⟨.polynomial 71, [36, 93, 14], ⟨156, true, (347757/1000000)⟩⟩]
def state84 : List Endpoint := [⟨156, true, (347757/1000000)⟩, ⟨489, true, (83493/250000)⟩, ⟨149, true, (19411/62500)⟩, ⟨139, true, (391023/1000000)⟩, ⟨359, true, (97427/250000)⟩, ⟨247, true, (314161/1000000)⟩, ⟨237, true, (16571/50000)⟩, ⟨235, true, (15877/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨156, true, (347757/1000000)⟩, ⟨489, true, (83493/250000)⟩, ⟨149, true, (19411/62500)⟩, ⟨139, true, (391023/1000000)⟩, ⟨359, true, (97427/250000)⟩, ⟨247, true, (314161/1000000)⟩, ⟨237, true, (16571/50000)⟩, ⟨235, true, (15877/40000)⟩, ⟨48, true, (341609/1000000)⟩, ⟨25, true, (1059/2500)⟩, ⟨24, true, (157231/500000)⟩, ⟨135, true, (177181/250000)⟩, ⟨249, true, (88931/125000)⟩, ⟨58, true, (185827/250000)⟩, ⟨35, true, (177181/250000)⟩, ⟨167, true, (156017/1000000)⟩, ⟨137, true, (189717/500000)⟩, ⟨378, true, (76773/500000)⟩, ⟨367, true, (54437/500000)⟩, ⟨78, true, (99437/250000)⟩, ⟨469, true, (45081/125000)⟩, ⟨236, true, (64773/500000)⟩, ⟨78, false, (303303/500000)⟩, ⟨689, false, (83013/200000)⟩, ⟨56, false, (105179/200000)⟩, ⟨357, true, (31219/200000)⟩, ⟨568, true, (161/625)⟩, ⟨179, true, (3893/31250)⟩, ⟨169, true, (205023/1000000)⟩, ⟨457, true, (93693/1000000)⟩, ⟨135, false, (8647/10000)⟩, ⟨134, false, (714627/1000000)⟩, ⟨234, true, (78033/500000)⟩, ⟨59, true, (2258/15625)⟩, ⟨28, true, (149301/1000000)⟩, ⟨289, true, (63287/125000)⟩, ⟨89, true, (132121/250000)⟩, ⟨18, true, (324671/1000000)⟩, ⟨568, false, (90713/200000)⟩, ⟨56, true, (32993/100000)⟩, ⟨268, true, (125269/1000000)⟩, ⟨356, true, (174379/1000000)⟩, ⟨345, true, (1353/10000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨478, false, (75891882721093/251000000000000)⟩, ⟨148, false, (289265186194971/502000000000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (22225562651/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 29, 32, 35, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 54, 57, 59, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 6, [13, 76, 33, 37, 53], ⟨15, true, (66199/500000)⟩⟩, ⟨.polynomial 10, [43, 44, 69, 12, 32], ⟨358, true, (74691/500000)⟩⟩, ⟨.polynomial 11, [34, 3, 14, 70, 51], ⟨248, true, (166363/1000000)⟩⟩, ⟨.polynomial 74, [72, 4, 71, 5, 52], ⟨148, true, (62397/250000)⟩⟩, ⟨.polynomial 14, [18, 69, 83, 2, 58], ⟨345, true, (135323/1000000)⟩⟩, ⟨.polynomial 75, [4, 30, 82, 16, 62], ⟨157, true, (98777/1000000)⟩⟩, ⟨.polynomial 90, [20, 67, 83, 47, 30], ⟨357, true, (156169/1000000)⟩⟩, ⟨.polynomial 76, [84, 33, 20, 68, 31], ⟨578, true, (177001/1000000)⟩⟩]
def state85 : List Endpoint := [⟨578, true, (177001/1000000)⟩, ⟨357, true, (156169/1000000)⟩, ⟨157, true, (98777/1000000)⟩, ⟨345, true, (135323/1000000)⟩, ⟨148, true, (62397/250000)⟩, ⟨248, true, (166363/1000000)⟩, ⟨358, true, (74691/500000)⟩, ⟨15, true, (66199/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 97, [47, 52, 83, 49, 46], ⟨36, true, (12003/100000)⟩⟩, ⟨.polynomial 100, [48, 68, 84, 9, 47], ⟨16, true, (69477/500000)⟩⟩, ⟨.polynomial 77, [44, 8, 23, 84, 62], ⟨38, true, (112007/1000000)⟩⟩, ⟨.polynomial 78, [23, 69, 46, 74, 57], ⟨279, true, (212747/1000000)⟩⟩, ⟨.polynomial 79, [74, 3, 15, 51, 16, 2, 42], ⟨69, true, (22473/100000)⟩⟩, ⟨.polynomial 81, [74, 2, 31, 26, 6, 88, 35], ⟨356, true, (174523/1000000)⟩⟩, ⟨.polynomial 83, [72, 87, 15, 84, 77, 54, 61], ⟨269, true, (169859/1000000)⟩⟩, ⟨.polynomial 26, [12, 81, 16, 36, 27, 59, 65], ⟨346, true, (161053/1000000)⟩⟩]
def state86 : List Endpoint := [⟨346, true, (161053/1000000)⟩, ⟨269, true, (169859/1000000)⟩, ⟨356, true, (174523/1000000)⟩, ⟨69, true, (22473/100000)⟩, ⟨279, true, (212747/1000000)⟩, ⟨38, true, (112007/1000000)⟩, ⟨16, true, (69477/500000)⟩, ⟨36, true, (12003/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 94, [97, 16, 23, 6, 25, 83, 73], ⟨126, true, (14477/100000)⟩⟩, ⟨.polynomial 91, [98, 43, 24, 92, 26, 61, 74], ⟨268, true, (392/3125)⟩⟩, ⟨.polynomial 102, [86, 3, 15, 84, 92, 38, 41], ⟨234, true, (156141/1000000)⟩⟩, ⟨.polynomial 84, [15, 85, 62, 39, 87, 47, 50], ⟨689, true, (105749/500000)⟩⟩, ⟨.polynomial 32, [89, 78, 63, 83, 88, 47, 68], ⟨379, true, (9/64)⟩⟩, ⟨.polynomial 33, [60, 79, 82, 57, 98, 1, 66], ⟨67, true, (144189/1000000)⟩⟩, ⟨.polynomial 101, [79, 99, 15], ⟨37, false, (313663/500000)⟩⟩, ⟨.polynomial 85, [14, 1, 41], ⟨37, true, (373093/1000000)⟩⟩]
def state87 : List Endpoint := [⟨37, true, (373093/1000000)⟩, ⟨37, false, (313663/500000)⟩, ⟨67, true, (144189/1000000)⟩, ⟨379, true, (9/64)⟩, ⟨689, true, (105749/500000)⟩, ⟨234, true, (156141/1000000)⟩, ⟨268, true, (392/3125)⟩, ⟨126, true, (14477/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨37, true, (373093/1000000)⟩, ⟨37, false, (313663/500000)⟩, ⟨67, true, (144189/1000000)⟩, ⟨379, true, (9/64)⟩, ⟨689, true, (105749/500000)⟩, ⟨234, true, (156141/1000000)⟩, ⟨268, true, (392/3125)⟩, ⟨126, true, (14477/100000)⟩, ⟨346, true, (161053/1000000)⟩, ⟨269, true, (169859/1000000)⟩, ⟨356, true, (174523/1000000)⟩, ⟨69, true, (22473/100000)⟩, ⟨279, true, (212747/1000000)⟩, ⟨36, true, (12003/100000)⟩, ⟨578, true, (177001/1000000)⟩, ⟨357, true, (156169/1000000)⟩, ⟨157, true, (98777/1000000)⟩, ⟨345, true, (135323/1000000)⟩, ⟨358, true, (74691/500000)⟩, ⟨15, true, (66199/500000)⟩, ⟨489, true, (83493/250000)⟩, ⟨149, true, (19411/62500)⟩, ⟨139, true, (391023/1000000)⟩, ⟨247, true, (314161/1000000)⟩, ⟨237, true, (16571/50000)⟩, ⟨48, true, (341609/1000000)⟩, ⟨25, true, (1059/2500)⟩, ⟨24, true, (157231/500000)⟩, ⟨135, true, (177181/250000)⟩, ⟨249, true, (88931/125000)⟩, ⟨58, true, (185827/250000)⟩, ⟨35, true, (177181/250000)⟩, ⟨167, true, (156017/1000000)⟩, ⟨137, true, (189717/500000)⟩, ⟨378, true, (76773/500000)⟩, ⟨367, true, (54437/500000)⟩, ⟨78, true, (99437/250000)⟩, ⟨56, false, (105179/200000)⟩, ⟨457, true, (93693/1000000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (269582803/502000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 48, 53, 67, 68, 69, 70, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 35, [70, 2, 54], ⟨56, true, (330189/1000000)⟩⟩, ⟨.polynomial 95, [0, 48, 69], ⟨568, false, (226653/500000)⟩⟩, ⟨.polynomial 92, [70, 13, 6], ⟨89, true, (132307/250000)⟩⟩, ⟨.polynomial 86, [9, 12, 7], ⟨289, true, (506797/1000000)⟩⟩, ⟨.polynomial 87, [42, 61, 20], ⟨145, true, (28547/100000)⟩⟩, ⟨.polynomial 45, [21, 59, 37], ⟨156, true, (173897/500000)⟩⟩, ⟨.polynomial 47, [33, 54], ⟨28, true, (149387/1000000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (71453/100000)⟩⟩]
def state88 : List Endpoint := [⟨134, false, (71453/100000)⟩, ⟨28, true, (149387/1000000)⟩, ⟨156, true, (173897/500000)⟩, ⟨145, true, (28547/100000)⟩, ⟨289, true, (506797/1000000)⟩, ⟨89, true, (132307/250000)⟩, ⟨568, false, (226653/500000)⟩, ⟨56, true, (330189/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 52, [25], ⟨135, false, (864677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 19, 8, 22, 78, 31, 64], ⟨169, true, (205269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 25, 80, 10, 29, 38], ⟨157, true, (24697/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 26, 81, 11, 80, 33, 66], ⟨179, true, (124621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [13, 47, 14, 25, 42, 30, 26], ⟨568, true, (257743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [62, 72, 24, 26, 38, 74, 33], ⟨468, true, (19467/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [63, 73, 25, 27, 50, 48, 65], ⟨678, true, (28713/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 69, 17, 85, 46, 25], ⟨357, true, (78097/500000)⟩⟩]
def state89 : List Endpoint := [⟨357, true, (78097/500000)⟩, ⟨678, true, (28713/200000)⟩, ⟨468, true, (19467/125000)⟩, ⟨568, true, (257743/1000000)⟩, ⟨179, true, (124621/1000000)⟩, ⟨157, true, (24697/250000)⟩, ⟨169, true, (205269/1000000)⟩, ⟨135, false, (864677/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 70, 18, 86, 41, 74, 2], ⟨478, true, (74029/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 71, 19, 87, 47, 4], ⟨578, true, (177027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 5, 86, 17, 65], ⟨56, false, (65719/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 1, 55, 89, 66], ⟨78, false, (151617/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 88, 22, 93, 44, 87], ⟨236, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [66, 73, 27, 28, 44, 78, 4], ⟨467, true, (25641/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 74, 28, 29, 51, 43, 42], ⟨469, true, (45093/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 75, 29, 30, 35, 11, 74], ⟨679, true, (111631/1000000)⟩⟩]
def state90 : List Endpoint := [⟨679, true, (111631/1000000)⟩, ⟨469, true, (45093/125000)⟩, ⟨467, true, (25641/200000)⟩, ⟨236, true, (3239/25000)⟩, ⟨78, false, (151617/250000)⟩, ⟨56, false, (65719/125000)⟩, ⟨578, true, (177027/1000000)⟩, ⟨478, true, (74029/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨679, true, (111631/1000000)⟩, ⟨469, true, (45093/125000)⟩, ⟨467, true, (25641/200000)⟩, ⟨236, true, (3239/25000)⟩, ⟨78, false, (151617/250000)⟩, ⟨56, false, (65719/125000)⟩, ⟨578, true, (177027/1000000)⟩, ⟨478, true, (74029/500000)⟩, ⟨357, true, (78097/500000)⟩, ⟨678, true, (28713/200000)⟩, ⟨468, true, (19467/125000)⟩, ⟨568, true, (257743/1000000)⟩, ⟨179, true, (124621/1000000)⟩, ⟨157, true, (24697/250000)⟩, ⟨169, true, (205269/1000000)⟩, ⟨135, false, (864677/1000000)⟩, ⟨134, false, (71453/100000)⟩, ⟨28, true, (149387/1000000)⟩, ⟨156, true, (173897/500000)⟩, ⟨289, true, (506797/1000000)⟩, ⟨89, true, (132307/250000)⟩, ⟨568, false, (226653/500000)⟩, ⟨56, true, (330189/1000000)⟩, ⟨379, true, (9/64)⟩, ⟨234, true, (156141/1000000)⟩, ⟨346, true, (161053/1000000)⟩, ⟨356, true, (174523/1000000)⟩, ⟨345, true, (135323/1000000)⟩, ⟨25, true, (1059/2500)⟩, ⟨137, true, (189717/500000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨349, false, (17917815694591729/25200400000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨258, false, (10285416267/12600200000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111664891/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 29, 32, 34, 41, 50, 57, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 13, 29, 8, 62, 28, 61], ⟨27, true, (29759/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [34, 41, 46, 8, 26, 32, 49], ⟨367, true, (54441/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [34, 42, 44, 8, 20, 43, 16], ⟨167, true, (78069/500000)⟩⟩, ⟨.polynomial 54, [1, 46], ⟨35, true, (177183/250000)⟩⟩, ⟨.polynomial 55, [47, 13], ⟨58, true, (148683/200000)⟩⟩, ⟨.polynomial 56, [57, 5], ⟨249, true, (711481/1000000)⟩⟩, ⟨.polynomial 57, [4, 49], ⟨135, true, (177183/250000)⟩⟩, ⟨.polynomial 0, [6, 66, 60], ⟨25, true, (53009/125000)⟩⟩]
def state91 : List Endpoint := [⟨25, true, (53009/125000)⟩, ⟨135, true, (177183/250000)⟩, ⟨249, true, (711481/1000000)⟩, ⟨58, true, (148683/200000)⟩, ⟨35, true, (177183/250000)⟩, ⟨167, true, (78069/500000)⟩, ⟨367, true, (54441/500000)⟩, ⟨27, true, (29759/125000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 59, [68, 65, 18], ⟨48, true, (42717/125000)⟩⟩, ⟨.polynomial 62, [12, 63, 35], ⟨235, true, (397083/1000000)⟩⟩, ⟨.polynomial 63, [13, 62, 8], ⟨237, true, (165721/500000)⟩⟩, ⟨.polynomial 65, [66, 63, 13], ⟨247, true, (62841/200000)⟩⟩, ⟨.polynomial 66, [20, 35, 54], ⟨359, true, (389819/1000000)⟩⟩, ⟨.polynomial 68, [62, 61, 27], ⟨139, true, (391269/1000000)⟩⟩, ⟨.polynomial 69, [60, 59, 26], ⟨149, true, (310621/1000000)⟩⟩, ⟨.polynomial 70, [22, 60, 55], ⟨489, true, (167029/500000)⟩⟩]
def state92 : List Endpoint := [⟨489, true, (167029/500000)⟩, ⟨149, true, (310621/1000000)⟩, ⟨139, true, (391269/1000000)⟩, ⟨359, true, (389819/1000000)⟩, ⟨247, true, (62841/200000)⟩, ⟨237, true, (165721/500000)⟩, ⟨235, true, (397083/1000000)⟩, ⟨48, true, (42717/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 71, [29, 59, 13], ⟨156, true, (173963/500000)⟩⟩, ⟨.polynomial 10, [44, 47, 67, 10, 33], ⟨358, true, (149413/1000000)⟩⟩, ⟨.polynomial 11, [42, 2, 12, 68, 52], ⟨248, true, (166421/1000000)⟩⟩, ⟨.polynomial 74, [70, 3, 69, 4, 53], ⟨148, true, (15603/62500)⟩⟩, ⟨.polynomial 90, [16, 63, 79, 46, 25], ⟨357, true, (78119/500000)⟩⟩, ⟨.polynomial 76, [80, 32, 16, 64, 26], ⟨578, true, (88547/500000)⟩⟩, ⟨.polynomial 97, [44, 53, 79, 48, 43], ⟨36, true, (60097/500000)⟩⟩, ⟨.polynomial 100, [45, 64, 80, 6, 44], ⟨16, true, (139121/1000000)⟩⟩]
def state93 : List Endpoint := [⟨16, true, (139121/1000000)⟩, ⟨36, true, (60097/500000)⟩, ⟨578, true, (88547/500000)⟩, ⟨357, true, (78119/500000)⟩, ⟨148, true, (15603/62500)⟩, ⟨248, true, (166421/1000000)⟩, ⟨358, true, (149413/1000000)⟩, ⟨156, true, (173963/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 77, [41, 6, 19, 80, 61], ⟨38, true, (112041/1000000)⟩⟩, ⟨.polynomial 78, [19, 65, 44, 70, 58], ⟨279, true, (5321/25000)⟩⟩, ⟨.polynomial 79, [70, 3, 12, 48, 13, 2, 41], ⟨69, true, (112529/500000)⟩⟩, ⟨.polynomial 81, [70, 2, 25, 22, 6, 84, 31], ⟨356, true, (10913/62500)⟩⟩, ⟨.polynomial 26, [9, 76, 12, 31, 22, 59, 63], ⟨346, true, (161081/1000000)⟩⟩, ⟨.polynomial 94, [91, 12, 19, 5, 21, 78, 68], ⟨126, true, (144939/1000000)⟩⟩, ⟨.polynomial 91, [92, 41, 20, 87, 22, 61, 69], ⟨268, true, (62767/500000)⟩⟩, ⟨.polynomial 84, [11, 79, 61, 32, 81, 45, 47], ⟨689, true, (211607/1000000)⟩⟩]
def state94 : List Endpoint := [⟨689, true, (211607/1000000)⟩, ⟨268, true, (62767/500000)⟩, ⟨126, true, (144939/1000000)⟩, ⟨346, true, (161081/1000000)⟩, ⟨356, true, (10913/62500)⟩, ⟨69, true, (112529/500000)⟩, ⟨279, true, (5321/25000)⟩, ⟨38, true, (112041/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨689, true, (211607/1000000)⟩, ⟨268, true, (62767/500000)⟩, ⟨126, true, (144939/1000000)⟩, ⟨346, true, (161081/1000000)⟩, ⟨356, true, (10913/62500)⟩, ⟨69, true, (112529/500000)⟩, ⟨279, true, (5321/25000)⟩, ⟨16, true, (139121/1000000)⟩, ⟨36, true, (60097/500000)⟩, ⟨578, true, (88547/500000)⟩, ⟨357, true, (78119/500000)⟩, ⟨358, true, (149413/1000000)⟩, ⟨489, true, (167029/500000)⟩, ⟨149, true, (310621/1000000)⟩, ⟨139, true, (391269/1000000)⟩, ⟨247, true, (62841/200000)⟩, ⟨237, true, (165721/500000)⟩, ⟨48, true, (42717/125000)⟩, ⟨135, true, (177183/250000)⟩, ⟨249, true, (711481/1000000)⟩, ⟨58, true, (148683/200000)⟩, ⟨35, true, (177183/250000)⟩, ⟨367, true, (54441/500000)⟩, ⟨236, true, (3239/25000)⟩, ⟨56, false, (65719/125000)⟩, ⟨89, true, (132307/250000)⟩, ⟨56, true, (330189/1000000)⟩, ⟨138, true, (9433/31250)⟩, ⟨368, true, (7241/62500)⟩, ⟨589, false, (21737733581/31500500000)⟩, ⟨489, false, (67073667007937721/126002000000000000)⟩, ⟨128, false, (51070197989/63001000000)⟩, ⟨39, false, (3266514459/3937562500)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 30, 35, 37, 52, 54, 62, 63, 64, 65, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 90, 91, 93, 94] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 33, [26, 34, 37, 25, 49, 0, 29], ⟨67, true, (144339/1000000)⟩⟩, ⟨.polynomial 101, [34, 50, 11], ⟨37, false, (627257/1000000)⟩⟩, ⟨.polynomial 35, [51, 1, 39], ⟨56, true, (330339/1000000)⟩⟩, ⟨.polynomial 37, [10, 50, 38], ⟨18, true, (325121/1000000)⟩⟩, ⟨.polynomial 39, [27, 49, 8], ⟨235, true, (24823/62500)⟩⟩, ⟨.polynomial 40, [49, 11, 41], ⟨259, true, (9971/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 28, 5, 14, 26, 17, 15], ⟨568, true, (128913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [39, 48, 12, 15, 24, 49, 19], ⟨468, true, (15581/100000)⟩⟩]
def state95 : List Endpoint := [⟨468, true, (15581/100000)⟩, ⟨568, true, (128913/500000)⟩, ⟨259, true, (9971/25000)⟩, ⟨235, true, (24823/62500)⟩, ⟨18, true, (325121/1000000)⟩, ⟨56, true, (330339/1000000)⟩, ⟨37, false, (627257/1000000)⟩, ⟨67, true, (144339/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [32, 45, 7, 57, 29, 12], ⟨357, true, (156253/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [33, 46, 8, 58, 26, 49, 1], ⟨478, true, (148109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [34, 47, 9, 59, 30, 3], ⟨578, true, (177109/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [42, 46, 12, 13, 30, 24, 23], ⟨469, true, (451/1250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [42, 46, 50, 2, 15, 40, 53], ⟨367, true, (108887/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 47, 49, 2, 31, 40, 27], ⟨137, true, (379637/1000000)⟩⟩]
def state96 : List Endpoint := [⟨137, true, (379637/1000000)⟩, ⟨367, true, (108887/1000000)⟩, ⟨469, true, (451/1250)⟩, ⟨578, true, (177109/1000000)⟩, ⟨478, true, (148109/1000000)⟩, ⟨357, true, (156253/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-42717/125000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-148683/200000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-325121/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-24823/62500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-711481/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-9971/25000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-165721/500000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-108887/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-156253/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-330339/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-62841/200000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-451/1250),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310621/1000000),[])]
def factor31 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-10913/62500),[])]
def factor33 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-379637/1000000),[])]
def factor36 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (42717/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((42717/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (148683/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((148683/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (325121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((325121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (24823/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((24823/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (711481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((711481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (9971/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((9971/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨237, true, (165721/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((165721/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (108887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((108887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (156253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((156253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (330339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((330339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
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
  · have he := hb (⟨247, true, (62841/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((62841/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (451/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((451/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.simple_cap_costs.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨149, true, (310621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (10913/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((10913/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (379637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((379637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((133717/1000000),(133823/250000)), ((128799/1000000),(6354/15625)), ((638537/1000000),(82347/100000)), ((232001/500000),(331582803/502000000)), ((638537/1000000),(82347/100000)), ((232001/500000),(855767/1000000)), ((175133/500000),(127257/200000)), ((45339/200000),(15413/31250)), ((498021/1000000),(161281/250000)), ((559377/1000000),(795083/1000000)), ((857917/1000000),1), ((133717/1000000),(79697/250000)), ((128799/1000000),(424713/1000000)), ((203973/250000),1)]

def box0 : Box := [((31/251),(275687/500000)), ((31/251),(479327/1000000)), ((122193/200000),(220/251)), ((22291/50000),(331582803/502000000)), ((122193/200000),(220/251)), ((224313/500000),(220/251)), ((41309/125000),(87393/125000)), ((43301/200000),(140057/250000)), ((498021/1000000),(180341/250000)), ((274013/500000),(841123/1000000)), ((410489/500000),1), ((31/251),(79697/250000)), ((31/251),(12341/25000)), ((162347/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(22291/50000)⟩, ⟨0,11,false,(79697/250000)⟩, ⟨1,10,true,(410489/500000)⟩, ⟨2,0,false,(275687/500000)⟩, ⟨2,5,true,(224313/500000)⟩, ⟨3,1,false,(479327/1000000)⟩, ⟨4,12,false,(12341/25000)⟩, ⟨4,13,true,(162347/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(275687/500000)), ((31/251),(17311/40000)), ((122193/200000),(413411/500000)), ((22291/50000),(331582803/502000000)), ((122193/200000),(220/251)), ((224313/500000),(220/251)), ((41309/125000),(670223/1000000)), ((43301/200000),(68041/125000)), ((498021/1000000),(14247/20000)), ((274013/500000),(841123/1000000)), ((103063/125000),1), ((31/251),(79697/250000)), ((31/251),(95531/200000)), ((162347/200000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(95531/200000)⟩, ⟨6,2,false,(413411/500000)⟩, ⟨6,10,true,(103063/125000)⟩, ⟨7,1,false,(17311/40000)⟩, ⟨8,6,false,(670223/1000000)⟩, ⟨9,8,false,(11187/15625)⟩, ⟨10,8,false,(14247/20000)⟩, ⟨11,7,false,(68041/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(275687/500000)), ((31/251),(17311/40000)), ((628449/1000000),(413411/500000)), ((22291/50000),(331582803/502000000)), ((628449/1000000),(413411/500000)), ((224313/500000),(220/251)), ((41309/125000),(329113/500000)), ((43301/200000),(2541/5000)), ((498021/1000000),(34931/50000)), ((137243/250000),(808721/1000000)), ((103063/125000),1), ((31/251),(79697/250000)), ((31/251),(95531/200000)), ((162347/200000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(329113/500000)⟩, ⟨13,9,false,(808721/1000000)⟩, ⟨14,9,true,(137243/250000)⟩, ⟨15,7,false,(2541/5000)⟩, ⟨16,4,true,(628449/1000000)⟩, ⟨16,8,false,(34931/50000)⟩, ⟨17,2,true,(628449/1000000)⟩, ⟨17,4,false,(413411/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13223/100000),(548523/1000000)), ((12653/100000),(17311/40000)), ((628449/1000000),(411981/500000)), ((22291/50000),(331582803/502000000)), ((628449/1000000),(411981/500000)), ((224313/500000),(86723/100000)), ((41309/125000),(329113/500000)), ((43301/200000),(2541/5000)), ((498021/1000000),(34931/50000)), ((137243/250000),(808721/1000000)), ((103063/125000),1), ((13223/100000),(79697/250000)), ((12653/100000),(95531/200000)), ((162347/200000),1)]
def cutGroup3 : List Cut := [⟨18,0,true,(13223/100000)⟩, ⟨19,11,true,(13223/100000)⟩, ⟨20,2,false,(411981/500000)⟩, ⟨21,4,false,(411981/500000)⟩, ⟨22,5,false,(86723/100000)⟩, ⟨23,12,true,(12653/100000)⟩, ⟨24,1,true,(12653/100000)⟩, ⟨25,0,false,(548523/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((66673/500000),(542109/1000000)), ((126723/1000000),(17311/40000)), ((628449/1000000),(411981/500000)), ((28631/62500),(331582803/502000000)), ((628449/1000000),(411981/500000)), ((458467/1000000),(86723/100000)), ((41309/125000),(329113/500000)), ((43301/200000),(2541/5000)), ((498021/1000000),(34931/50000)), ((137243/250000),(808721/1000000)), ((428369/500000),1), ((133383/1000000),(79697/250000)), ((126723/1000000),(95531/200000)), ((162347/200000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(66673/500000)⟩, ⟨27,1,true,(126723/1000000)⟩, ⟨0,3,true,(28631/62500)⟩, ⟨1,10,true,(428369/500000)⟩, ⟨2,0,false,(542109/1000000)⟩, ⟨2,5,true,(458467/1000000)⟩, ⟨28,12,true,(126723/1000000)⟩, ⟨29,11,true,(133383/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66673/500000),(542109/1000000)), ((126723/1000000),(413743/1000000)), ((628449/1000000),(823577/1000000)), ((28631/62500),(331582803/502000000)), ((628449/1000000),(411981/500000)), ((458467/1000000),(860413/1000000)), ((1066/3125),(163871/250000)), ((43301/200000),(2541/5000)), ((498021/1000000),(34931/50000)), ((137243/250000),(808721/1000000)), ((428369/500000),1), ((133383/1000000),(79697/250000)), ((126723/1000000),(212561/500000)), ((32589/40000),1)]
def cutGroup5 : List Cut := [⟨3,1,false,(213397/500000)⟩, ⟨4,13,true,(32589/40000)⟩, ⟨5,12,false,(212561/500000)⟩, ⟨6,2,false,(823577/1000000)⟩, ⟨30,5,false,(860413/1000000)⟩, ⟨7,1,false,(413743/1000000)⟩, ⟨31,6,true,(1066/3125)⟩, ⟨8,6,false,(163871/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66673/500000),(542109/1000000)), ((126723/1000000),(413743/1000000)), ((628449/1000000),(823577/1000000)), ((28631/62500),(331582803/502000000)), ((628449/1000000),(411981/500000)), ((458467/1000000),(860413/1000000)), ((1066/3125),(10006/15625)), ((113179/500000),(502927/1000000)), ((498021/1000000),(166033/250000)), ((138643/250000),(795179/1000000)), ((428369/500000),1), ((133383/1000000),(79697/250000)), ((126723/1000000),(212561/500000)), ((32589/40000),1)]
def cutGroup6 : List Cut := [⟨9,8,false,(166033/250000)⟩, ⟨32,6,false,(129833/200000)⟩, ⟨33,9,true,(27561/50000)⟩, ⟨11,7,false,(502927/1000000)⟩, ⟨34,7,true,(113179/500000)⟩, ⟨12,6,false,(10006/15625)⟩, ⟨13,9,false,(795179/1000000)⟩, ⟨14,9,true,(138643/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8341/62500),(542109/1000000)), ((126723/1000000),(413743/1000000)), ((636683/1000000),(823553/1000000)), ((28631/62500),(331582803/502000000)), ((636683/1000000),(823553/1000000)), ((458467/1000000),(860413/1000000)), ((1066/3125),(10006/15625)), ((113179/500000),(502927/1000000)), ((498021/1000000),(646941/1000000)), ((138643/250000),(795179/1000000)), ((428369/500000),1), ((8341/62500),(79697/250000)), ((126723/1000000),(212561/500000)), ((32589/40000),1)]
def cutGroup7 : List Cut := [⟨16,4,true,(636683/1000000)⟩, ⟨16,8,false,(646941/1000000)⟩, ⟨17,2,true,(636683/1000000)⟩, ⟨17,4,false,(823577/1000000)⟩, ⟨18,0,true,(8341/62500)⟩, ⟨19,11,true,(8341/62500)⟩, ⟨20,2,false,(823553/1000000)⟩, ⟨21,4,false,(823553/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((133693/1000000),(133823/250000)), ((31993/250000),(413743/1000000)), ((636683/1000000),(823553/1000000)), ((232001/500000),(331582803/502000000)), ((636683/1000000),(823553/1000000)), ((229407/500000),(860413/1000000)), ((1066/3125),(10006/15625)), ((113179/500000),(502927/1000000)), ((498021/1000000),(646941/1000000)), ((138643/250000),(795179/1000000)), ((857917/1000000),1), ((8341/62500),(79697/250000)), ((12793/100000),(212561/500000)), ((32589/40000),1)]
def cutGroup8 : List Cut := [⟨23,12,true,(12793/100000)⟩, ⟨24,1,true,(12793/100000)⟩, ⟨26,0,true,(133693/1000000)⟩, ⟨27,1,true,(31993/250000)⟩, ⟨0,3,true,(232001/500000)⟩, ⟨1,10,true,(857917/1000000)⟩, ⟨2,0,false,(133823/250000)⟩, ⟨2,5,true,(229407/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133693/1000000),(133823/250000)), ((31993/250000),(6354/15625)), ((636683/1000000),(82347/100000)), ((232001/500000),(331582803/502000000)), ((636683/1000000),(823553/1000000)), ((229407/500000),(855767/1000000)), ((1066/3125),(10006/15625)), ((113179/500000),(502927/1000000)), ((498021/1000000),(646941/1000000)), ((559377/1000000),(795179/1000000)), ((857917/1000000),1), ((133701/1000000),(79697/250000)), ((31993/250000),(424713/1000000)), ((203973/250000),1)]
def cutGroup9 : List Cut := [⟨28,12,true,(31993/250000)⟩, ⟨29,11,true,(133701/1000000)⟩, ⟨4,13,true,(203973/250000)⟩, ⟨5,12,false,(424713/1000000)⟩, ⟨6,2,false,(82347/100000)⟩, ⟨30,5,false,(855767/1000000)⟩, ⟨7,1,false,(6354/15625)⟩, ⟨35,9,true,(559377/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((133693/1000000),(133823/250000)), ((31993/250000),(6354/15625)), ((636683/1000000),(82347/100000)), ((232001/500000),(331582803/502000000)), ((638537/1000000),(823553/1000000)), ((232001/500000),(855767/1000000)), ((175133/500000),(127257/200000)), ((45339/200000),(15413/31250)), ((498021/1000000),(161281/250000)), ((559377/1000000),(795083/1000000)), ((857917/1000000),1), ((133701/1000000),(79697/250000)), ((31993/250000),(424713/1000000)), ((203973/250000),1)]
def cutGroup10 : List Cut := [⟨31,6,true,(175133/500000)⟩, ⟨8,6,false,(127257/200000)⟩, ⟨11,7,false,(15413/31250)⟩, ⟨34,7,true,(45339/200000)⟩, ⟨13,9,false,(795083/1000000)⟩, ⟨16,4,true,(638537/1000000)⟩, ⟨16,8,false,(161281/250000)⟩, ⟨36,5,true,(232001/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨17,2,true,(638537/1000000)⟩, ⟨17,4,false,(82347/100000)⟩, ⟨18,0,true,(133717/1000000)⟩, ⟨19,11,true,(133717/1000000)⟩, ⟨23,12,true,(128799/1000000)⟩, ⟨24,1,true,(128799/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state96, e.Holds (areaVars W)) :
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
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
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
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  exact coordinate_bounds p hbox hs hstate96


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((33312891959/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-281965820777/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((7116459166539/125500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-86258809763/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-128486469529/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-29408077617/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-73435069733079/502000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4393018079/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-243366944667/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1753479021/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-176404287613/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12817050667/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7044522709/62500000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-39248485339/1000000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((28963181441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((131076761391/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((158670387131/250000000000))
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

def seeds : List Endpoint := [⟨589, false, (634282263133/1000000000000)⟩, ⟨578, false, (359714114257/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨378, false, (332187901037/1000000000000)⟩, ⟨139, false, (319222977243/500000000000)⟩, ⟨138, false, (512886040277/1000000000000)⟩, ⟨137, false, (285987048659/500000000000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨357, false, (325449/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨134, false, (367010598053953/502000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨129, false, (422108584719/1000000000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨245, false, (158670387131/250000000000)⟩, ⟨235, false, (694671/1000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨45, false, (131076761391/200000000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨24, false, (2299074290263/3921875000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (29163806399/62500000000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (15361951587897/100400000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (90749861251/500000000000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨289, true, (11325746403/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (243366944667/1000000000000)⟩, ⟨258, true, (39798212321/125000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (232001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨38, true, (114718087489/1000000000000)⟩, ⟨37, true, (281965820777/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (121418456397/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (634282263133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((634282263133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (359714114257/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((359714114257/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (16159555779/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((16159555779/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (12730423766551/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((12730423766551/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (7117466987269/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((7117466987269/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (278382740817173/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((278382740817173/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (267999/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((267999/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (332187901037/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((332187901037/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (319222977243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((319222977243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (512886040277/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((512886040277/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (285987048659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((285987048659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (694671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((694671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (325449/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((325449/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (82347/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((82347/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (175237390417807/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((175237390417807/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (95432009266853/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((95432009266853/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (367010598053953/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((367010598053953/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (871201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((871201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (422108584719/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((422108584719/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (786604641779/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((786604641779/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (694671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((694671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (401520181927/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((401520181927/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (521357358239/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((521357358239/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (416971156659431/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((416971156659431/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (158670387131/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((158670387131/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (694671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((694671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (866283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((866283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (866283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((866283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (264456869/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((264456869/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (131076761391/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((131076761391/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (770149410231/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((770149410231/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (82347/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((82347/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (32048502935993/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((32048502935993/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (78721649961/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((78721649961/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2299074290263/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2299074290263/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (29163806399/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-29163806399/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (15361951587897/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-15361951587897/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (90749861251/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-90749861251/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (232001/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-232001/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (17653/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-17653/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (11325746403/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-11325746403/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (243366944667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-243366944667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (39798212321/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-39798212321/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (232001/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-232001/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (0,4,5) true (18151497064007/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-18151497064007/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (114718087489/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-114718087489/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (281965820777/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-281965820777/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (121418456397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-121418456397/1000000000000))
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
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 1 6 8
def clause : Clause := [[(1,[16, 578]), (-1,[168, 57]), (-1,[68, 157]), (-1,[18, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (1,[169, 357]), (-1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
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
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (-1,[78, 479]), (1,[79, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 4 7 8 9
def clause : Clause := [[(1,[478, 269]), (-1,[789, 246]), (-1,[489, 267]), (-1,[479, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(-1,[457, 789]), (1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C108.terms (by simpa [C108.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 85, 71], ⟨25, true, (153709/500000)⟩⟩, ⟨.polynomial 1, [75, 73, 51], ⟨245, true, (339007/1000000)⟩⟩, ⟨.polynomial 2, [65, 54, 48], ⟨349, true, (367499/1000000)⟩⟩, ⟨.polynomial 3, [101, 90, 99, 96, 36], ⟨13, true, (58109/500000)⟩⟩, ⟨.polynomial 4, [97, 84, 95, 90, 31], ⟨36, true, (111451/1000000)⟩⟩, ⟨.polynomial 5, [89, 86, 88, 87, 31], ⟨15, true, (13057/125000)⟩⟩, ⟨.polynomial 6, [71, 63, 68, 67, 22], ⟨358, true, (2432/15625)⟩⟩, ⟨.polynomial 7, [71, 60, 4, 66, 15], ⟨346, true, (121121/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (121121/1000000)⟩, ⟨358, true, (2432/15625)⟩, ⟨15, true, (13057/125000)⟩, ⟨36, true, (111451/1000000)⟩, ⟨13, true, (58109/500000)⟩, ⟨349, true, (367499/1000000)⟩, ⟨245, true, (339007/1000000)⟩, ⟨25, true, (153709/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 64, 5, 65, 24], ⟨389, true, (87867/500000)⟩⟩, ⟨.polynomial 9, [70, 62, 69, 68, 17], ⟨356, true, (141733/1000000)⟩⟩, ⟨.polynomial 10, [103, 81, 95, 89, 43], ⟨357, true, (28737/200000)⟩⟩, ⟨.polynomial 11, [101, 82, 96, 9, 44], ⟨457, true, (103457/1000000)⟩⟩, ⟨.polynomial 12, [97, 82, 96, 83, 45], ⟨578, true, (149501/1000000)⟩⟩, ⟨.polynomial 13, [7, 2, 98, 74, 44], ⟨157, true, (24151/250000)⟩⟩, ⟨.polynomial 14, [8, 52, 98, 56, 16], ⟨59, true, (2319/20000)⟩⟩, ⟨.polynomial 15, [111, 62, 96, 90, 33], ⟨14, true, (1637/10000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (1637/10000)⟩, ⟨59, true, (2319/20000)⟩, ⟨157, true, (24151/250000)⟩, ⟨578, true, (149501/1000000)⟩, ⟨457, true, (103457/1000000)⟩, ⟨357, true, (28737/200000)⟩, ⟨356, true, (141733/1000000)⟩, ⟨389, true, (87867/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 58, 97, 77, 24], ⟨15, true, (118021/1000000)⟩⟩, ⟨.polynomial 17, [109, 58, 102, 72, 29], ⟨67, true, (107149/1000000)⟩⟩, ⟨.polynomial 18, [76, 59, 73, 4, 30], ⟨167, true, (26833/250000)⟩⟩, ⟨.polynomial 19, [92, 54, 85, 65, 22], ⟨279, true, (193709/1000000)⟩⟩, ⟨.polynomial 20, [74, 5, 11, 106, 73, 104, 51], ⟨689, true, (151013/1000000)⟩⟩, ⟨.polynomial 21, [63, 112, 77, 105, 81, 103, 34], ⟨89, true, (171309/500000)⟩⟩, ⟨.polynomial 22, [57, 20, 67, 93, 68, 92, 42], ⟨478, true, (1567/12500)⟩⟩, ⟨.polynomial 23, [112, 14, 103, 20, 111, 76, 53], ⟨468, true, (99289/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (99289/1000000)⟩, ⟨478, true, (1567/12500)⟩, ⟨89, true, (171309/500000)⟩, ⟨689, true, (151013/1000000)⟩, ⟨279, true, (193709/1000000)⟩, ⟨167, true, (26833/250000)⟩, ⟨67, true, (107149/1000000)⟩, ⟨15, true, (118021/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 72, 95, 8, 109, 99, 30], ⟨27, true, (649/4000)⟩⟩, ⟨.polynomial 25, [8, 2, 107, 13, 109, 73, 27], ⟨47, true, (33479/250000)⟩⟩, ⟨.polynomial 26, [63, 111, 106, 12, 108, 67, 27], ⟨16, true, (1893/15625)⟩⟩, ⟨.polynomial 27, [107, 66, 6, 112, 5, 68, 28], ⟨69, true, (75833/500000)⟩⟩, ⟨.polynomial 28, [87, 67, 81, 14, 84, 69, 40], ⟨169, true, (133907/1000000)⟩⟩, ⟨.polynomial 29, [119, 66, 78, 2, 117, 73, 56], ⟨146, true, (1771/12500)⟩⟩, ⟨.polynomial 30, [23, 12, 114, 85, 121, 71, 61], ⟨678, true, (55793/500000)⟩⟩, ⟨.polynomial 31, [96, 12, 82, 86, 95, 72, 44], ⟨467, true, (106921/1000000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (106921/1000000)⟩, ⟨678, true, (55793/500000)⟩, ⟨146, true, (1771/12500)⟩, ⟨169, true, (133907/1000000)⟩, ⟨69, true, (75833/500000)⟩, ⟨16, true, (1893/15625)⟩, ⟨47, true, (33479/250000)⟩, ⟨27, true, (649/4000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨467, true, (106921/1000000)⟩, ⟨678, true, (55793/500000)⟩, ⟨146, true, (1771/12500)⟩, ⟨169, true, (133907/1000000)⟩, ⟨69, true, (75833/500000)⟩, ⟨16, true, (1893/15625)⟩, ⟨47, true, (33479/250000)⟩, ⟨27, true, (649/4000)⟩, ⟨468, true, (99289/1000000)⟩, ⟨478, true, (1567/12500)⟩, ⟨89, true, (171309/500000)⟩, ⟨279, true, (193709/1000000)⟩, ⟨167, true, (26833/250000)⟩, ⟨15, true, (118021/1000000)⟩, ⟨157, true, (24151/250000)⟩, ⟨578, true, (149501/1000000)⟩, ⟨457, true, (103457/1000000)⟩, ⟨357, true, (28737/200000)⟩, ⟨356, true, (141733/1000000)⟩, ⟨346, true, (121121/1000000)⟩, ⟨358, true, (2432/15625)⟩, ⟨36, true, (111451/1000000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨378, false, (332187901037/1000000000000)⟩, ⟨139, false, (319222977243/500000000000)⟩, ⟨138, false, (512886040277/1000000000000)⟩, ⟨137, false, (285987048659/500000000000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨357, false, (325449/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨245, false, (158670387131/250000000000)⟩, ⟨235, false, (694671/1000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨45, false, (131076761391/200000000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨24, false, (2299074290263/3921875000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (29163806399/62500000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (90749861251/500000000000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (243366944667/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (232001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨38, true, (114718087489/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 19, 20, 21, 22, 24, 25, 27, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 78, 79, 80, 81, 85, 87, 89, 91, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 116, 117, 118, 121, 122, 123, 125, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [61, 66, 68, 58, 20, 3, 34], ⟨689, true, (172537/1000000)⟩⟩, ⟨.polynomial 33, [74, 55, 69, 63, 72, 56, 27], ⟨379, true, (140201/1000000)⟩⟩, ⟨.polynomial 34, [92, 56, 61, 12, 91, 1, 24], ⟨67, true, (2911/25000)⟩⟩, ⟨.polynomial 35, [10, 92, 81], ⟨25, true, (1393/4000)⟩⟩, ⟨.polynomial 36, [25, 1, 71], ⟨37, true, (320891/1000000)⟩⟩, ⟨.polynomial 37, [96, 91, 13], ⟨48, true, (285289/1000000)⟩⟩, ⟨.polynomial 38, [95, 3, 65], ⟨56, true, (7561/25000)⟩⟩, ⟨.polynomial 39, [96, 53, 22], ⟨78, false, (311891/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, false, (311891/500000)⟩, ⟨56, true, (7561/25000)⟩, ⟨48, true, (285289/1000000)⟩, ⟨37, true, (320891/1000000)⟩, ⟨25, true, (1393/4000)⟩, ⟨67, true, (2911/25000)⟩, ⟨379, true, (140201/1000000)⟩, ⟨689, true, (172537/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 94, 64], ⟨18, true, (19197/62500)⟩⟩, ⟨.polynomial 41, [6, 95, 10], ⟨78, true, (160513/500000)⟩⟩, ⟨.polynomial 42, [95, 89, 28], ⟨235, true, (327733/1000000)⟩⟩, ⟨.polynomial 43, [92, 87, 11], ⟨247, true, (292921/1000000)⟩⟩, ⟨.polynomial 44, [90, 89, 26], ⟨125, true, (43297/100000)⟩⟩, ⟨.polynomial 45, [91, 24, 70], ⟨259, true, (379709/1000000)⟩⟩, ⟨.polynomial 46, [86, 12, 76], ⟨349, true, (4147/10000)⟩⟩, ⟨.polynomial 47, [32, 13, 72], ⟨359, true, (188443/500000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (188443/500000)⟩, ⟨349, true, (4147/10000)⟩, ⟨259, true, (379709/1000000)⟩, ⟨125, true, (43297/100000)⟩, ⟨247, true, (292921/1000000)⟩, ⟨235, true, (327733/1000000)⟩, ⟨78, true, (160513/500000)⟩, ⟨18, true, (19197/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [85, 83, 28], ⟨137, true, (73333/250000)⟩⟩, ⟨.polynomial 49, [86, 83, 20], ⟨139, true, (319907/1000000)⟩⟩, ⟨.polynomial 50, [34, 82, 32], ⟨145, true, (293061/1000000)⟩⟩, ⟨.polynomial 51, [28, 81, 73], ⟨489, true, (973/3125)⟩⟩, ⟨.polynomial 52, [34, 79, 32], ⟨156, true, (37117/125000)⟩⟩, ⟨.polynomial 53, [36, 78, 75], ⟨589, true, (335501/1000000)⟩⟩, ⟨.polynomial 54, [119, 69], ⟨28, true, (5413/40000)⟩⟩, ⟨.polynomial 55, [9, 75], ⟨59, true, (72977/500000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (72977/500000)⟩, ⟨28, true, (5413/40000)⟩, ⟨589, true, (335501/1000000)⟩, ⟨156, true, (37117/125000)⟩, ⟨489, true, (973/3125)⟩, ⟨145, true, (293061/1000000)⟩, ⟨139, true, (319907/1000000)⟩, ⟨137, true, (73333/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [15, 16], ⟨17, true, (119863/1000000)⟩⟩, ⟨.polynomial 57, [93, 56], ⟨378, true, (123007/1000000)⟩⟩, ⟨.polynomial 58, [7], ⟨134, false, (706939/1000000)⟩⟩, ⟨.polynomial 59, [97], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [81, 109, 119, 123, 80, 76], ⟨56, false, (547349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [81, 107, 118, 36, 127, 79], ⟨37, false, (56653/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [82, 108, 119, 37, 7, 76], ⟨78, false, (36903/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 109, 120, 38, 125, 20], ⟨357, true, (150881/1000000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (150881/1000000)⟩, ⟨78, false, (36903/62500)⟩, ⟨37, false, (56653/100000)⟩, ⟨56, false, (547349/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (706939/1000000)⟩, ⟨378, true, (123007/1000000)⟩, ⟨17, true, (119863/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [83, 51, 123, 53, 7, 15, 96], ⟨167, true, (127279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 51, 26, 54, 120, 15, 93], ⟨169, true, (176337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 2, 123, 29, 47, 104], ⟨157, true, (50001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [5, 102, 32, 56, 129, 3], ⟨356, true, (143607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [6, 103, 33, 57, 128, 110, 52], ⟨456, true, (160849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [86, 103, 41, 58, 31, 108, 17], ⟨468, true, (147819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [87, 104, 42, 59, 126, 58, 16], ⟨568, true, (61671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [88, 105, 43, 60, 29, 13, 93], ⟨678, true, (31611/250000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (31611/250000)⟩, ⟨568, true, (61671/250000)⟩, ⟨468, true, (147819/1000000)⟩, ⟨456, true, (160849/1000000)⟩, ⟨356, true, (143607/1000000)⟩, ⟨157, true, (50001/500000)⟩, ⟨169, true, (176337/1000000)⟩, ⟨167, true, (127279/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (31611/250000)⟩, ⟨568, true, (61671/250000)⟩, ⟨468, true, (147819/1000000)⟩, ⟨456, true, (160849/1000000)⟩, ⟨356, true, (143607/1000000)⟩, ⟨157, true, (50001/500000)⟩, ⟨169, true, (176337/1000000)⟩, ⟨167, true, (127279/1000000)⟩, ⟨357, true, (150881/1000000)⟩, ⟨78, false, (36903/62500)⟩, ⟨37, false, (56653/100000)⟩, ⟨56, false, (547349/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (706939/1000000)⟩, ⟨59, true, (72977/500000)⟩, ⟨156, true, (37117/125000)⟩, ⟨489, true, (973/3125)⟩, ⟨139, true, (319907/1000000)⟩, ⟨137, true, (73333/250000)⟩, ⟨359, true, (188443/500000)⟩, ⟨349, true, (4147/10000)⟩, ⟨125, true, (43297/100000)⟩, ⟨247, true, (292921/1000000)⟩, ⟨18, true, (19197/62500)⟩, ⟨56, true, (7561/25000)⟩, ⟨48, true, (285289/1000000)⟩, ⟨25, true, (1393/4000)⟩, ⟨67, true, (2911/25000)⟩, ⟨379, true, (140201/1000000)⟩, ⟨689, true, (172537/1000000)⟩, ⟨467, true, (106921/1000000)⟩, ⟨146, true, (1771/12500)⟩, ⟨47, true, (33479/250000)⟩, ⟨279, true, (193709/1000000)⟩, ⟨457, true, (103457/1000000)⟩, ⟨358, true, (2432/15625)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨378, false, (332187901037/1000000000000)⟩, ⟨139, false, (319222977243/500000000000)⟩, ⟨138, false, (512886040277/1000000000000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨357, false, (325449/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨245, false, (158670387131/250000000000)⟩, ⟨235, false, (694671/1000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨45, false, (131076761391/200000000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (232001/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨38, true, (114718087489/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 22, 23, 24, 25, 27, 28, 31, 33, 34, 36, 37, 38, 39, 40, 42, 46, 51, 56, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 132, 133, 134, 136, 138] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 34, 94, 32, 92, 72, 70], ⟨179, true, (119393/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [12, 70, 28, 95, 26, 75, 3], ⟨478, true, (67493/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 71, 29, 96, 95, 3], ⟨578, true, (159831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [62, 4, 94, 27, 101, 100], ⟨36, true, (22911/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [63, 5, 95, 28, 63], ⟨56, false, (526599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 5, 96, 32, 105, 95, 94], ⟨236, true, (15287/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [62, 9, 91, 93, 94, 27], ⟨126, true, (131433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 38, 0, 94, 96, 86, 83], ⟨368, true, (4553/40000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (4553/40000)⟩, ⟨126, true, (131433/1000000)⟩, ⟨236, true, (15287/125000)⟩, ⟨56, false, (526599/1000000)⟩, ⟨36, true, (22911/200000)⟩, ⟨578, true, (159831/1000000)⟩, ⟨478, true, (67493/500000)⟩, ⟨179, true, (119393/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [62, 38, 91, 95, 94, 41], ⟨269, true, (158349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [60, 76, 91, 2, 31, 82, 7], ⟨467, true, (123651/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [61, 77, 92, 3, 96, 82, 26], ⟨469, true, (10421/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [62, 78, 93, 4, 44, 10, 77], ⟨679, true, (108027/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [62, 41, 3, 94, 111, 35, 104], ⟨16, true, (32981/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [60, 28, 90, 17, 113, 39, 112], ⟨26, true, (121827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 19, 32, 22, 114, 40, 113], ⟨27, true, (183923/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [60, 83, 43, 23, 94, 89, 31], ⟨478, true, (140427/1000000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (140427/1000000)⟩, ⟨27, true, (183923/1000000)⟩, ⟨26, true, (121827/1000000)⟩, ⟨16, true, (32981/250000)⟩, ⟨679, true, (108027/1000000)⟩, ⟨469, true, (10421/31250)⟩, ⟨467, true, (123651/1000000)⟩, ⟨269, true, (158349/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 22, 91, 93, 96, 36], ⟨346, true, (127997/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 23, 92, 94, 95, 36], ⟨356, true, (155991/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [61, 24, 93, 95, 65, 88], ⟨156, false, (28501/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 24, 92, 53, 114, 43, 6], ⟨67, true, (34213/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [61, 25, 93, 54, 45, 113, 43], ⟨78, true, (360423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [62, 26, 94, 55, 23, 22, 88], ⟨678, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 29, 91, 27, 103, 102, 5], ⟨347, true, (193653/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 30, 92, 28, 58, 99, 15], ⟨378, true, (4691/31250)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (4691/31250)⟩, ⟨347, true, (193653/1000000)⟩, ⟨678, true, (129893/1000000)⟩, ⟨78, true, (360423/1000000)⟩, ⟨67, true, (34213/250000)⟩, ⟨156, false, (28501/50000)⟩, ⟨356, true, (155991/1000000)⟩, ⟨346, true, (127997/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨378, true, (4691/31250)⟩, ⟨347, true, (193653/1000000)⟩, ⟨678, true, (129893/1000000)⟩, ⟨78, true, (360423/1000000)⟩, ⟨67, true, (34213/250000)⟩, ⟨356, true, (155991/1000000)⟩, ⟨478, true, (140427/1000000)⟩, ⟨27, true, (183923/1000000)⟩, ⟨26, true, (121827/1000000)⟩, ⟨16, true, (32981/250000)⟩, ⟨679, true, (108027/1000000)⟩, ⟨469, true, (10421/31250)⟩, ⟨467, true, (123651/1000000)⟩, ⟨269, true, (158349/1000000)⟩, ⟨368, true, (4553/40000)⟩, ⟨236, true, (15287/125000)⟩, ⟨56, false, (526599/1000000)⟩, ⟨36, true, (22911/200000)⟩, ⟨578, true, (159831/1000000)⟩, ⟨179, true, (119393/1000000)⟩, ⟨568, true, (61671/250000)⟩, ⟨468, true, (147819/1000000)⟩, ⟨456, true, (160849/1000000)⟩, ⟨157, true, (50001/500000)⟩, ⟨169, true, (176337/1000000)⟩, ⟨357, true, (150881/1000000)⟩, ⟨78, false, (36903/62500)⟩, ⟨37, false, (56653/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (706939/1000000)⟩, ⟨59, true, (72977/500000)⟩, ⟨156, true, (37117/125000)⟩, ⟨139, true, (319907/1000000)⟩, ⟨379, true, (140201/1000000)⟩, ⟨689, true, (172537/1000000)⟩, ⟨47, true, (33479/250000)⟩, ⟨358, true, (2432/15625)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨378, false, (332187901037/1000000000000)⟩, ⟨138, false, (512886040277/1000000000000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨357, false, (325449/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨235, false, (694671/1000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨38, true, (114718087489/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 52, 53, 56, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 118, 119, 120, 121, 123, 124] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [37, 64, 66, 18, 75, 73, 32], ⟨137, true, (87539/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 65, 67, 19, 6, 15, 73], ⟨367, true, (105289/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [39, 66, 68, 20, 33, 67, 26], ⟨167, true, (143901/1000000)⟩⟩, ⟨.polynomial 60, [1, 70], ⟨35, true, (705139/1000000)⟩⟩, ⟨.polynomial 61, [71, 6], ⟨58, true, (729743/1000000)⟩⟩, ⟨.polynomial 62, [85, 15], ⟨249, true, (707877/1000000)⟩⟩, ⟨.polynomial 63, [4, 73], ⟨135, true, (705139/1000000)⟩⟩, ⟨.polynomial 64, [15, 95, 90], ⟨24, true, (307827/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (307827/1000000)⟩, ⟨135, true, (705139/1000000)⟩, ⟨249, true, (707877/1000000)⟩, ⟨58, true, (729743/1000000)⟩, ⟨35, true, (705139/1000000)⟩, ⟨167, true, (143901/1000000)⟩, ⟨367, true, (105289/1000000)⟩, ⟨137, true, (87539/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [15, 95, 89], ⟨25, true, (369923/1000000)⟩⟩, ⟨.polynomial 65, [26, 13, 7], ⟨37, true, (44587/125000)⟩⟩, ⟨.polynomial 66, [98, 95, 31], ⟨48, true, (333819/1000000)⟩⟩, ⟨.polynomial 67, [98, 15, 78], ⟨56, true, (80713/250000)⟩⟩, ⟨.polynomial 68, [70, 0, 97], ⟨568, false, (450431/1000000)⟩⟩, ⟨.polynomial 69, [22, 98, 78], ⟨18, true, (79481/250000)⟩⟩, ⟨.polynomial 70, [29, 96, 19], ⟨235, true, (371287/1000000)⟩⟩, ⟨.polynomial 71, [30, 95, 13], ⟨237, true, (64117/200000)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (64117/200000)⟩, ⟨235, true, (371287/1000000)⟩, ⟨18, true, (79481/250000)⟩, ⟨568, false, (450431/1000000)⟩, ⟨56, true, (80713/250000)⟩, ⟨48, true, (333819/1000000)⟩, ⟨37, true, (44587/125000)⟩, ⟨25, true, (369923/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [99, 98, 38], ⟨245, true, (346849/1000000)⟩⟩, ⟨.polynomial 72, [100, 97, 29], ⟨247, true, (309651/1000000)⟩⟩, ⟨.polynomial 73, [100, 97, 38], ⟨258, true, (108171/250000)⟩⟩, ⟨.polynomial 74, [98, 32, 53], ⟨289, true, (211943/500000)⟩⟩, ⟨.polynomial 75, [45, 53, 86], ⟨359, true, (192041/500000)⟩⟩, ⟨.polynomial 76, [95, 35, 86], ⟨138, true, (11993/40000)⟩⟩, ⟨.polynomial 77, [96, 94, 46], ⟨139, true, (362337/1000000)⟩⟩, ⟨.polynomial 78, [93, 92, 42], ⟨149, true, (305393/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (305393/1000000)⟩, ⟨139, true, (362337/1000000)⟩, ⟨138, true, (11993/40000)⟩, ⟨359, true, (192041/500000)⟩, ⟨289, true, (211943/500000)⟩, ⟨258, true, (108171/250000)⟩, ⟨247, true, (309651/1000000)⟩, ⟨245, true, (346849/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [30, 93, 88], ⟨489, true, (326427/1000000)⟩⟩, ⟨.polynomial 80, [48, 92, 22], ⟨156, true, (336903/1000000)⟩⟩, ⟨.polynomial 4, [22, 111, 116, 14, 84], ⟨36, true, (59227/500000)⟩⟩, ⟨.polynomial 5, [22, 113, 57, 13, 84], ⟨15, true, (65953/500000)⟩⟩, ⟨.polynomial 81, [120, 64, 24, 112, 84], ⟨38, true, (57619/500000)⟩⟩, ⟨.polynomial 82, [13, 105, 113, 30, 72], ⟨234, true, (143967/1000000)⟩⟩, ⟨.polynomial 6, [108, 8, 106, 23, 59], ⟨358, true, (10477/62500)⟩⟩, ⟨.polynomial 83, [1, 6, 25, 107, 79], ⟨248, true, (161607/1000000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (161607/1000000)⟩, ⟨358, true, (10477/62500)⟩, ⟨234, true, (143967/1000000)⟩, ⟨38, true, (57619/500000)⟩, ⟨15, true, (65953/500000)⟩, ⟨36, true, (59227/500000)⟩, ⟨156, true, (336903/1000000)⟩, ⟨489, true, (326427/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [109, 7, 108, 8, 80], ⟨148, true, (257627/1000000)⟩⟩, ⟨.polynomial 10, [29, 114, 120, 18, 96], ⟨357, true, (79479/500000)⟩⟩, ⟨.polynomial 11, [123, 115, 121, 17, 97], ⟨457, true, (20923/200000)⟩⟩, ⟨.polynomial 13, [7, 1, 122, 28, 96], ⟨157, true, (52549/500000)⟩⟩, ⟨.polynomial 85, [123, 56, 31, 103, 52], ⟨578, true, (172441/1000000)⟩⟩, ⟨.polynomial 86, [25, 102, 122, 11, 24], ⟨16, true, (68109/500000)⟩⟩, ⟨.polynomial 87, [28, 119, 125, 22, 84], ⟨27, true, (193539/1000000)⟩⟩, ⟨.polynomial 88, [74, 103, 42, 108, 79], ⟨79, true, (162127/1000000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (162127/1000000)⟩, ⟨27, true, (193539/1000000)⟩, ⟨16, true, (68109/500000)⟩, ⟨578, true, (172441/1000000)⟩, ⟨157, true, (52549/500000)⟩, ⟨457, true, (20923/200000)⟩, ⟨357, true, (79479/500000)⟩, ⟨148, true, (257627/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨79, true, (162127/1000000)⟩, ⟨27, true, (193539/1000000)⟩, ⟨16, true, (68109/500000)⟩, ⟨578, true, (172441/1000000)⟩, ⟨157, true, (52549/500000)⟩, ⟨457, true, (20923/200000)⟩, ⟨357, true, (79479/500000)⟩, ⟨148, true, (257627/1000000)⟩, ⟨248, true, (161607/1000000)⟩, ⟨358, true, (10477/62500)⟩, ⟨38, true, (57619/500000)⟩, ⟨15, true, (65953/500000)⟩, ⟨36, true, (59227/500000)⟩, ⟨156, true, (336903/1000000)⟩, ⟨489, true, (326427/1000000)⟩, ⟨139, true, (362337/1000000)⟩, ⟨138, true, (11993/40000)⟩, ⟨359, true, (192041/500000)⟩, ⟨289, true, (211943/500000)⟩, ⟨258, true, (108171/250000)⟩, ⟨247, true, (309651/1000000)⟩, ⟨245, true, (346849/1000000)⟩, ⟨237, true, (64117/200000)⟩, ⟨235, true, (371287/1000000)⟩, ⟨18, true, (79481/250000)⟩, ⟨56, true, (80713/250000)⟩, ⟨48, true, (333819/1000000)⟩, ⟨25, true, (369923/1000000)⟩, ⟨24, true, (307827/1000000)⟩, ⟨135, true, (705139/1000000)⟩, ⟨249, true, (707877/1000000)⟩, ⟨58, true, (729743/1000000)⟩, ⟨35, true, (705139/1000000)⟩, ⟨167, true, (143901/1000000)⟩, ⟨367, true, (105289/1000000)⟩, ⟨137, true, (87539/250000)⟩, ⟨378, true, (4691/31250)⟩, ⟨67, true, (34213/250000)⟩, ⟨469, true, (10421/31250)⟩, ⟨368, true, (4553/40000)⟩, ⟨236, true, (15287/125000)⟩, ⟨169, true, (176337/1000000)⟩, ⟨78, false, (36903/62500)⟩, ⟨37, false, (56653/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (706939/1000000)⟩, ⟨379, true, (140201/1000000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨138, false, (512886040277/1000000000000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 51, 54, 55, 64, 66, 67, 68, 69, 73, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [35, 76, 46, 77, 57], ⟨179, true, (119943/1000000)⟩⟩, ⟨.polynomial 19, [31, 72, 19, 77, 50], ⟨279, true, (51881/250000)⟩⟩, ⟨.polynomial 90, [77, 14, 17, 27, 19, 4, 57], ⟨69, true, (218971/1000000)⟩⟩, ⟨.polynomial 21, [78, 13, 18, 34, 20, 27, 58], ⟨89, true, (120599/250000)⟩⟩, ⟨.polynomial 91, [78, 14, 38, 35, 10, 93, 46], ⟨356, true, (43329/250000)⟩⟩, ⟨.polynomial 22, [76, 26, 19, 90, 81, 24, 65], ⟨478, true, (148061/1000000)⟩⟩, ⟨.polynomial 92, [84, 46, 15, 93, 87, 92, 50], ⟨268, true, (5819/50000)⟩⟩, ⟨.polynomial 93, [78, 94, 21, 91, 83, 0, 57], ⟨269, true, (175727/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (175727/1000000)⟩, ⟨268, true, (5819/50000)⟩, ⟨478, true, (148061/1000000)⟩, ⟨356, true, (43329/250000)⟩, ⟨89, true, (120599/250000)⟩, ⟨69, true, (218971/1000000)⟩, ⟨279, true, (51881/250000)⟩, ⟨179, true, (119943/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [16, 87, 22, 48, 38, 47, 66], ⟨346, true, (3889/25000)⟩⟩, ⟨.polynomial 95, [34, 45, 98, 15, 40, 43, 52], ⟨568, true, (247261/1000000)⟩⟩, ⟨.polynomial 25, [21, 4, 34, 15, 41, 87, 58], ⟨47, true, (14933/100000)⟩⟩, ⟨.polynomial 96, [106, 24, 34, 13, 38, 91, 79], ⟨126, true, (35311/250000)⟩⟩, ⟨.polynomial 29, [105, 84, 90, 14, 38, 25, 77], ⟨146, true, (36653/200000)⟩⟩, ⟨.polynomial 30, [22, 50, 44, 47, 23, 87, 81], ⟨678, true, (67089/500000)⟩⟩, ⟨.polynomial 97, [109, 4, 37, 103, 41, 53, 82], ⟨268, true, (120989/1000000)⟩⟩, ⟨.polynomial 98, [22, 94, 31, 53, 96, 56, 60], ⟨689, true, (4963/25000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (4963/25000)⟩, ⟨268, true, (120989/1000000)⟩, ⟨678, true, (67089/500000)⟩, ⟨146, true, (36653/200000)⟩, ⟨126, true, (35311/250000)⟩, ⟨47, true, (14933/100000)⟩, ⟨568, true, (247261/1000000)⟩, ⟨346, true, (3889/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [98, 87, 32, 92, 97, 15, 67], ⟨379, true, (37053/250000)⟩⟩, ⟨.polynomial 34, [42, 88, 91, 13, 108, 1, 64], ⟨67, true, (73587/500000)⟩⟩, ⟨.polynomial 35, [19, 109, 103], ⟨25, true, (379539/1000000)⟩⟩, ⟨.polynomial 36, [31, 1, 53], ⟨37, true, (370917/1000000)⟩⟩, ⟨.polynomial 99, [9, 20, 96], ⟨49, true, (404457/1000000)⟩⟩, ⟨.polynomial 38, [112, 3, 95], ⟨56, true, (166587/500000)⟩⟩, ⟨.polynomial 100, [87, 111, 12], ⟨56, false, (263011/500000)⟩⟩, ⟨.polynomial 100, [1, 88, 112], ⟨568, false, (440109/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, false, (440109/1000000)⟩, ⟨56, false, (263011/500000)⟩, ⟨56, true, (166587/500000)⟩, ⟨49, true, (404457/1000000)⟩, ⟨37, true, (370917/1000000)⟩, ⟨25, true, (379539/1000000)⟩, ⟨67, true, (73587/500000)⟩, ⟨379, true, (37053/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [26, 113, 96], ⟨18, true, (161109/500000)⟩⟩, ⟨.polynomial 41, [7, 114, 11], ⟨78, true, (23397/62500)⟩⟩, ⟨.polynomial 101, [115, 23, 10], ⟨89, true, (510491/1000000)⟩⟩, ⟨.polynomial 42, [67, 113, 22], ⟨235, true, (97153/250000)⟩⟩, ⟨.polynomial 102, [114, 13, 18], ⟨258, true, (369/800)⟩⟩, ⟨.polynomial 45, [114, 27, 102], ⟨259, true, (98381/250000)⟩⟩, ⟨.polynomial 103, [15, 22, 14], ⟨289, true, (123809/250000)⟩⟩, ⟨.polynomial 104, [86, 26, 111], ⟨156, false, (278577/500000)⟩⟩]
def state20 : List Endpoint := [⟨156, false, (278577/500000)⟩, ⟨289, true, (123809/250000)⟩, ⟨259, true, (98381/250000)⟩, ⟨258, true, (369/800)⟩, ⟨235, true, (97153/250000)⟩, ⟨89, true, (510491/1000000)⟩, ⟨78, true, (23397/62500)⟩, ⟨18, true, (161109/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 50, [37, 109, 36], ⟨145, true, (302713/1000000)⟩⟩, ⟨.polynomial 105, [110, 109, 32], ⟨149, true, (305943/1000000)⟩⟩, ⟨.polynomial 51, [28, 110, 105], ⟨489, true, (334061/1000000)⟩⟩, ⟨.polynomial 52, [39, 109, 68], ⟨156, true, (341999/1000000)⟩⟩, ⟨.polynomial 53, [39, 109, 107], ⟨589, true, (358441/1000000)⟩⟩, ⟨.polynomial 54, [65, 103], ⟨28, true, (149307/1000000)⟩⟩, ⟨.polynomial 106, [13, 91], ⟨13, true, (5021/31250)⟩⟩, ⟨.polynomial 55, [9, 109], ⟨59, true, (30253/200000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (30253/200000)⟩, ⟨13, true, (5021/31250)⟩, ⟨28, true, (149307/1000000)⟩, ⟨589, true, (358441/1000000)⟩, ⟨156, true, (341999/1000000)⟩, ⟨489, true, (334061/1000000)⟩, ⟨149, true, (305943/1000000)⟩, ⟨145, true, (302713/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨59, true, (30253/200000)⟩, ⟨13, true, (5021/31250)⟩, ⟨28, true, (149307/1000000)⟩, ⟨589, true, (358441/1000000)⟩, ⟨156, true, (341999/1000000)⟩, ⟨489, true, (334061/1000000)⟩, ⟨149, true, (305943/1000000)⟩, ⟨145, true, (302713/1000000)⟩, ⟨156, false, (278577/500000)⟩, ⟨289, true, (123809/250000)⟩, ⟨258, true, (369/800)⟩, ⟨235, true, (97153/250000)⟩, ⟨89, true, (510491/1000000)⟩, ⟨78, true, (23397/62500)⟩, ⟨18, true, (161109/500000)⟩, ⟨568, false, (440109/1000000)⟩, ⟨56, false, (263011/500000)⟩, ⟨56, true, (166587/500000)⟩, ⟨49, true, (404457/1000000)⟩, ⟨37, true, (370917/1000000)⟩, ⟨25, true, (379539/1000000)⟩, ⟨67, true, (73587/500000)⟩, ⟨379, true, (37053/250000)⟩, ⟨689, true, (4963/25000)⟩, ⟨268, true, (120989/1000000)⟩, ⟨146, true, (36653/200000)⟩, ⟨126, true, (35311/250000)⟩, ⟨47, true, (14933/100000)⟩, ⟨346, true, (3889/25000)⟩, ⟨269, true, (175727/1000000)⟩, ⟨478, true, (148061/1000000)⟩, ⟨356, true, (43329/250000)⟩, ⟨69, true, (218971/1000000)⟩, ⟨279, true, (51881/250000)⟩, ⟨27, true, (193539/1000000)⟩, ⟨457, true, (20923/200000)⟩, ⟨358, true, (10477/62500)⟩, ⟨38, true, (57619/500000)⟩, ⟨15, true, (65953/500000)⟩, ⟨36, true, (59227/500000)⟩, ⟨139, true, (362337/1000000)⟩, ⟨138, true, (11993/40000)⟩, ⟨247, true, (309651/1000000)⟩, ⟨237, true, (64117/200000)⟩, ⟨48, true, (333819/1000000)⟩, ⟨135, true, (705139/1000000)⟩, ⟨249, true, (707877/1000000)⟩, ⟨58, true, (729743/1000000)⟩, ⟨35, true, (705139/1000000)⟩, ⟨167, true, (143901/1000000)⟩, ⟨367, true, (105289/1000000)⟩, ⟨137, true, (87539/250000)⟩, ⟨378, true, (4691/31250)⟩, ⟨37, false, (56653/100000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨359, false, (694671/1000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨247, false, (521357358239/1000000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 34, 35, 37, 38, 41, 45, 49, 50, 51, 52, 55, 56, 60, 62, 66, 69, 70, 71, 72, 73, 74, 75, 76, 83, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 107, [43, 68], ⟨234, true, (157203/1000000)⟩⟩, ⟨.polynomial 108, [0], ⟨123, true, (157203/1000000)⟩⟩, ⟨.polynomial 58, [9], ⟨134, false, (697287/1000000)⟩⟩, ⟨.polynomial 59, [48], ⟨345, false, (294861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 95, 101, 38, 52, 15], ⟨357, true, (40379/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 96, 102, 39, 52, 15], ⟨578, true, (43969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 37, 23, 45, 102, 46, 87], ⟨169, true, (201973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [81, 2, 104, 26, 44, 78], ⟨78, false, (7319/12500)⟩⟩]
def state22 : List Endpoint := [⟨78, false, (7319/12500)⟩, ⟨169, true, (201973/1000000)⟩, ⟨578, true, (43969/250000)⟩, ⟨357, true, (40379/250000)⟩, ⟨345, false, (294861/1000000)⟩, ⟨134, false, (697287/1000000)⟩, ⟨123, true, (157203/1000000)⟩, ⟨234, true, (157203/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 3, 105, 27, 46, 53], ⟨157, true, (26377/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 4, 106, 28, 105, 49, 90], ⟨179, true, (61709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [63, 60, 31, 49, 109, 99, 45], ⟨456, true, (85527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [64, 61, 32, 50, 58, 47, 5], ⟨568, true, (273823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 97, 44, 51, 56, 99, 17], ⟨468, true, (159157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 98, 45, 52, 26, 65, 90], ⟨678, true, (143213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [30, 94, 35, 111, 61, 2], ⟨578, true, (177429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [86, 3, 110, 32, 86], ⟨56, false, (24973/50000)⟩⟩]
def state23 : List Endpoint := [⟨56, false, (24973/50000)⟩, ⟨578, true, (177429/1000000)⟩, ⟨678, true, (143213/1000000)⟩, ⟨468, true, (159157/1000000)⟩, ⟨568, true, (273823/1000000)⟩, ⟨456, true, (85527/500000)⟩, ⟨179, true, (61709/500000)⟩, ⟨157, true, (26377/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [87, 4, 111, 33, 86, 19], ⟨689, false, (401629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 3, 112, 38, 118, 60, 111], ⟨236, true, (32287/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 43, 44, 111, 112, 105, 59], ⟨368, true, (116157/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [84, 97, 43, 45, 61, 102, 49], ⟨467, true, (128501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [85, 98, 44, 46, 66, 26, 25], ⟨469, true, (22407/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [86, 99, 45, 47, 54, 11, 98], ⟨679, true, (55609/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [86, 45, 51, 46, 122, 36, 118], ⟨16, true, (69617/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [84, 27, 109, 54, 124, 43, 123], ⟨26, true, (1567/12500)⟩⟩]
def state24 : List Endpoint := [⟨26, true, (1567/12500)⟩, ⟨16, true, (69617/500000)⟩, ⟨679, true, (55609/500000)⟩, ⟨469, true, (22407/62500)⟩, ⟨467, true, (128501/1000000)⟩, ⟨368, true, (116157/1000000)⟩, ⟨236, true, (32287/250000)⟩, ⟨689, false, (401629/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [85, 15, 75, 19, 125, 44, 124], ⟨27, true, (107421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [85, 104, 47, 20, 112, 109, 30], ⟨478, true, (18631/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [85, 17, 109, 61, 70, 73, 40], ⟨78, true, (39521/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [83, 104, 109, 1, 45, 39], ⟨79, true, (20971/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [84, 105, 110, 2, 56, 9, 113], ⟨367, true, (108717/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [37, 78, 109, 20, 65, 70, 10], ⟨378, true, (160109/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [84, 107, 109, 15, 75, 71, 70], ⟨137, true, (376739/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [85, 108, 110, 16, 35, 109, 24], ⟨167, true, (19999/125000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (19999/125000)⟩, ⟨137, true, (376739/1000000)⟩, ⟨378, true, (160109/1000000)⟩, ⟨367, true, (108717/1000000)⟩, ⟨79, true, (20971/125000)⟩, ⟨78, true, (39521/100000)⟩, ⟨478, true, (18631/125000)⟩, ⟨27, true, (107421/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (19999/125000)⟩, ⟨137, true, (376739/1000000)⟩, ⟨378, true, (160109/1000000)⟩, ⟨367, true, (108717/1000000)⟩, ⟨79, true, (20971/125000)⟩, ⟨78, true, (39521/100000)⟩, ⟨478, true, (18631/125000)⟩, ⟨27, true, (107421/500000)⟩, ⟨26, true, (1567/12500)⟩, ⟨16, true, (69617/500000)⟩, ⟨679, true, (55609/500000)⟩, ⟨469, true, (22407/62500)⟩, ⟨467, true, (128501/1000000)⟩, ⟨368, true, (116157/1000000)⟩, ⟨236, true, (32287/250000)⟩, ⟨689, false, (401629/1000000)⟩, ⟨56, false, (24973/50000)⟩, ⟨678, true, (143213/1000000)⟩, ⟨468, true, (159157/1000000)⟩, ⟨568, true, (273823/1000000)⟩, ⟨456, true, (85527/500000)⟩, ⟨179, true, (61709/500000)⟩, ⟨157, true, (26377/250000)⟩, ⟨78, false, (7319/12500)⟩, ⟨169, true, (201973/1000000)⟩, ⟨357, true, (40379/250000)⟩, ⟨345, false, (294861/1000000)⟩, ⟨134, false, (697287/1000000)⟩, ⟨123, true, (157203/1000000)⟩, ⟨234, true, (157203/1000000)⟩, ⟨59, true, (30253/200000)⟩, ⟨13, true, (5021/31250)⟩, ⟨28, true, (149307/1000000)⟩, ⟨289, true, (123809/250000)⟩, ⟨568, false, (440109/1000000)⟩, ⟨56, true, (166587/500000)⟩, ⟨379, true, (37053/250000)⟩, ⟨268, true, (120989/1000000)⟩, ⟨47, true, (14933/100000)⟩, ⟨356, true, (43329/250000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 41, 47, 49, 54, 56, 59, 63, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [3, 64], ⟨35, true, (708567/1000000)⟩⟩, ⟨.polynomial 61, [65, 18], ⟨58, true, (743063/1000000)⟩⟩, ⟨.polynomial 62, [76, 12], ⟨249, true, (177767/250000)⟩⟩, ⟨.polynomial 63, [6, 67], ⟨135, true, (708567/1000000)⟩⟩, ⟨.polynomial 64, [12, 86, 81], ⟨24, true, (973/3125)⟩⟩, ⟨.polynomial 0, [12, 86, 80], ⟨25, true, (200421/500000)⟩⟩, ⟨.polynomial 66, [88, 85, 24], ⟨48, true, (345157/1000000)⟩⟩, ⟨.polynomial 109, [45, 11, 73], ⟨49, true, (205049/500000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (205049/500000)⟩, ⟨48, true, (345157/1000000)⟩, ⟨25, true, (200421/500000)⟩, ⟨24, true, (973/3125)⟩, ⟨135, true, (708567/1000000)⟩, ⟨249, true, (177767/250000)⟩, ⟨58, true, (743063/1000000)⟩, ⟨35, true, (708567/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [17, 87, 70], ⟨18, true, (162617/500000)⟩⟩, ⟨.polynomial 70, [23, 85, 48], ⟨235, true, (49433/125000)⟩⟩, ⟨.polynomial 71, [24, 84, 13], ⟨237, true, (66173/200000)⟩⟩, ⟨.polynomial 1, [88, 87, 31], ⟨245, true, (178527/500000)⟩⟩, ⟨.polynomial 72, [89, 86, 24], ⟨247, true, (314501/1000000)⟩⟩, ⟨.polynomial 73, [89, 50, 32], ⟨258, true, (121953/250000)⟩⟩, ⟨.polynomial 75, [39, 50, 77], ⟨359, true, (50341/125000)⟩⟩, ⟨.polynomial 76, [85, 28, 77], ⟨138, true, (302157/1000000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (302157/1000000)⟩, ⟨359, true, (50341/125000)⟩, ⟨258, true, (121953/250000)⟩, ⟨247, true, (314501/1000000)⟩, ⟨245, true, (178527/500000)⟩, ⟨237, true, (66173/200000)⟩, ⟨235, true, (49433/125000)⟩, ⟨18, true, (162617/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [86, 85, 40], ⟨139, true, (387973/1000000)⟩⟩, ⟨.polynomial 78, [84, 83, 38], ⟨149, true, (154709/500000)⟩⟩, ⟨.polynomial 79, [24, 84, 79], ⟨489, true, (41881/125000)⟩⟩, ⟨.polynomial 80, [41, 83, 19], ⟨156, true, (717/2000)⟩⟩, ⟨.polynomial 5, [18, 100, 50, 11, 74], ⟨15, true, (68281/500000)⟩⟩, ⟨.polynomial 6, [94, 5, 92, 17, 48], ⟨358, true, (171/1000)⟩⟩, ⟨.polynomial 83, [51, 3, 19, 93, 69], ⟨248, true, (85081/500000)⟩⟩, ⟨.polynomial 84, [95, 4, 94, 5, 70], ⟨148, true, (263893/1000000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (263893/1000000)⟩, ⟨248, true, (85081/500000)⟩, ⟨358, true, (171/1000)⟩, ⟨15, true, (68281/500000)⟩, ⟨156, true, (717/2000)⟩, ⟨489, true, (41881/125000)⟩, ⟨149, true, (154709/500000)⟩, ⟨139, true, (387973/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 10, [23, 99, 105, 14, 84], ⟨357, true, (81517/500000)⟩⟩, ⟨.polynomial 11, [108, 100, 106, 13, 85], ⟨457, true, (53061/500000)⟩⟩, ⟨.polynomial 13, [5, 1, 107, 22, 84], ⟨157, true, (5353/50000)⟩⟩, ⟨.polynomial 110, [26, 91, 108, 66, 43], ⟨357, true, (164207/1000000)⟩⟩, ⟨.polynomial 85, [109, 47, 26, 92, 44], ⟨578, true, (37869/200000)⟩⟩, ⟨.polynomial 111, [64, 42, 108, 68, 63], ⟨36, true, (124557/1000000)⟩⟩, ⟨.polynomial 86, [65, 92, 109, 10, 64], ⟨16, true, (73079/500000)⟩⟩, ⟨.polynomial 88, [69, 92, 36, 97, 74], ⟨79, true, (178591/1000000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (178591/1000000)⟩, ⟨16, true, (73079/500000)⟩, ⟨36, true, (124557/1000000)⟩, ⟨578, true, (37869/200000)⟩, ⟨357, true, (164207/1000000)⟩, ⟨157, true, (5353/50000)⟩, ⟨457, true, (53061/500000)⟩, ⟨357, true, (81517/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 89, [33, 98, 68, 99, 80], ⟨179, true, (32101/250000)⟩⟩, ⟨.polynomial 112, [7, 94, 99, 4, 76], ⟨579, true, (96903/1000000)⟩⟩, ⟨.polynomial 113, [66, 12, 32, 112, 86], ⟨38, true, (117847/1000000)⟩⟩, ⟨.polynomial 19, [32, 96, 68, 101, 77], ⟨279, true, (27649/125000)⟩⟩, ⟨.polynomial 90, [101, 6, 19, 71, 21, 5, 82], ⟨69, true, (6063/25000)⟩⟩, ⟨.polynomial 21, [102, 2, 20, 35, 22, 28, 83], ⟨89, true, (261229/500000)⟩⟩, ⟨.polynomial 91, [102, 3, 41, 36, 10, 117, 61], ⟨356, true, (11423/62500)⟩⟩, ⟨.polynomial 22, [100, 27, 20, 114, 105, 25, 90], ⟨478, true, (78981/500000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (78981/500000)⟩, ⟨356, true, (11423/62500)⟩, ⟨89, true, (261229/500000)⟩, ⟨69, true, (6063/25000)⟩, ⟨279, true, (27649/125000)⟩, ⟨38, true, (117847/1000000)⟩, ⟨579, true, (96903/1000000)⟩, ⟨179, true, (32101/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [108, 54, 18, 117, 111, 116, 66], ⟨268, true, (31/250)⟩⟩, ⟨.polynomial 93, [102, 118, 22, 115, 107, 0, 84], ⟨269, true, (181053/1000000)⟩⟩, ⟨.polynomial 114, [36, 43, 117, 73, 123, 70, 88], ⟨27, true, (43857/200000)⟩⟩, ⟨.polynomial 94, [20, 112, 24, 57, 40, 56, 92], ⟨346, true, (162639/1000000)⟩⟩, ⟨.polynomial 25, [23, 4, 35, 18, 42, 111, 85], ⟨47, true, (154943/1000000)⟩⟩, ⟨.polynomial 96, [130, 25, 35, 14, 39, 115, 103], ⟨126, true, (38987/250000)⟩⟩, ⟨.polynomial 29, [129, 108, 114, 15, 39, 26, 101], ⟨146, true, (197347/1000000)⟩⟩, ⟨.polynomial 97, [132, 66, 37, 126, 41, 60, 105], ⟨268, true, (132129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (132129/1000000)⟩, ⟨146, true, (197347/1000000)⟩, ⟨126, true, (38987/250000)⟩, ⟨47, true, (154943/1000000)⟩, ⟨346, true, (162639/1000000)⟩, ⟨27, true, (43857/200000)⟩, ⟨269, true, (181053/1000000)⟩, ⟨268, true, (31/250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨268, true, (132129/1000000)⟩, ⟨146, true, (197347/1000000)⟩, ⟨126, true, (38987/250000)⟩, ⟨47, true, (154943/1000000)⟩, ⟨346, true, (162639/1000000)⟩, ⟨27, true, (43857/200000)⟩, ⟨269, true, (181053/1000000)⟩, ⟨478, true, (78981/500000)⟩, ⟨356, true, (11423/62500)⟩, ⟨89, true, (261229/500000)⟩, ⟨69, true, (6063/25000)⟩, ⟨279, true, (27649/125000)⟩, ⟨579, true, (96903/1000000)⟩, ⟨179, true, (32101/250000)⟩, ⟨79, true, (178591/1000000)⟩, ⟨16, true, (73079/500000)⟩, ⟨36, true, (124557/1000000)⟩, ⟨578, true, (37869/200000)⟩, ⟨157, true, (5353/50000)⟩, ⟨457, true, (53061/500000)⟩, ⟨148, true, (263893/1000000)⟩, ⟨248, true, (85081/500000)⟩, ⟨358, true, (171/1000)⟩, ⟨15, true, (68281/500000)⟩, ⟨149, true, (154709/500000)⟩, ⟨139, true, (387973/1000000)⟩, ⟨138, true, (302157/1000000)⟩, ⟨247, true, (314501/1000000)⟩, ⟨237, true, (66173/200000)⟩, ⟨49, true, (205049/500000)⟩, ⟨48, true, (345157/1000000)⟩, ⟨24, true, (973/3125)⟩, ⟨135, true, (708567/1000000)⟩, ⟨249, true, (177767/250000)⟩, ⟨58, true, (743063/1000000)⟩, ⟨35, true, (708567/1000000)⟩, ⟨167, true, (19999/125000)⟩, ⟨137, true, (376739/1000000)⟩, ⟨378, true, (160109/1000000)⟩, ⟨367, true, (108717/1000000)⟩, ⟨78, true, (39521/100000)⟩, ⟨469, true, (22407/62500)⟩, ⟨236, true, (32287/250000)⟩, ⟨689, false, (401629/1000000)⟩, ⟨56, false, (24973/50000)⟩, ⟨468, true, (159157/1000000)⟩, ⟨169, true, (201973/1000000)⟩, ⟨134, false, (697287/1000000)⟩, ⟨56, true, (166587/500000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 30, 31, 32, 35, 37, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 59, 62, 63, 64, 66, 72, 75, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 115, [24, 87, 88, 45, 29, 71, 43], ⟨14, true, (101731/500000)⟩⟩, ⟨.polynomial 116, [80, 7, 22, 78, 87, 42, 44], ⟨234, true, (82171/500000)⟩⟩, ⟨.polynomial 98, [22, 79, 28, 43, 81, 48, 49], ⟨689, true, (217489/1000000)⟩⟩, ⟨.polynomial 33, [83, 73, 29, 77, 82, 16, 56], ⟨379, true, (75011/500000)⟩⟩, ⟨.polynomial 34, [52, 74, 76, 13, 93, 1, 53], ⟨67, true, (157343/1000000)⟩⟩, ⟨.polynomial 35, [10, 94, 88], ⟨25, true, (81057/200000)⟩⟩, ⟨.polynomial 36, [22, 1, 45], ⟨37, true, (390617/1000000)⟩⟩, ⟨.polynomial 99, [10, 21, 81], ⟨49, true, (213267/500000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (213267/500000)⟩, ⟨37, true, (390617/1000000)⟩, ⟨25, true, (81057/200000)⟩, ⟨67, true, (157343/1000000)⟩, ⟨379, true, (75011/500000)⟩, ⟨689, true, (217489/1000000)⟩, ⟨234, true, (82171/500000)⟩, ⟨14, true, (101731/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [97, 3, 80], ⟨56, true, (343343/1000000)⟩⟩, ⟨.polynomial 100, [0, 73, 96], ⟨568, false, (21497/50000)⟩⟩, ⟨.polynomial 40, [25, 97, 81], ⟨18, true, (166079/500000)⟩⟩, ⟨.polynomial 101, [98, 21, 8], ⟨89, true, (553009/1000000)⟩⟩, ⟨.polynomial 42, [54, 96, 20], ⟨235, true, (101229/250000)⟩⟩, ⟨.polynomial 45, [96, 24, 25], ⟨259, true, (82219/200000)⟩⟩, ⟨.polynomial 103, [14, 20, 11], ⟨289, true, (530671/1000000)⟩⟩, ⟨.polynomial 104, [70, 23, 93], ⟨156, false, (273851/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, false, (273851/500000)⟩, ⟨289, true, (530671/1000000)⟩, ⟨259, true, (82219/200000)⟩, ⟨235, true, (101229/250000)⟩, ⟨89, true, (553009/1000000)⟩, ⟨18, true, (166079/500000)⟩, ⟨568, false, (21497/50000)⟩, ⟨56, true, (343343/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [35, 91, 34], ⟨145, true, (153091/500000)⟩⟩, ⟨.polynomial 105, [92, 91, 30], ⟨149, true, (78601/250000)⟩⟩, ⟨.polynomial 51, [25, 92, 88], ⟨489, true, (171981/500000)⟩⟩, ⟨.polynomial 52, [37, 91, 55], ⟨156, true, (90013/250000)⟩⟩, ⟨.polynomial 53, [37, 32, 90], ⟨589, true, (23703/62500)⟩⟩, ⟨.polynomial 54, [52, 86], ⟨28, true, (151021/1000000)⟩⟩, ⟨.polynomial 55, [8, 91], ⟨59, true, (158019/1000000)⟩⟩, ⟨.polynomial 58, [6], ⟨134, false, (346909/500000)⟩⟩]
def state34 : List Endpoint := [⟨134, false, (346909/500000)⟩, ⟨59, true, (158019/1000000)⟩, ⟨28, true, (151021/1000000)⟩, ⟨589, true, (23703/62500)⟩, ⟨156, true, (90013/250000)⟩, ⟨489, true, (171981/500000)⟩, ⟨149, true, (78601/250000)⟩, ⟨145, true, (153091/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [93, 107, 113, 29, 59, 11], ⟨357, true, (16443/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 33, 16, 41, 113, 50, 98], ⟨169, true, (215987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [93, 1, 115, 19, 93], ⟨37, false, (14151/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [94, 2, 116, 20, 50, 59], ⟨157, true, (107291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [1, 67, 23, 44, 119, 109, 47], ⟨456, true, (87379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [2, 68, 24, 45, 63, 51, 46], ⟨568, true, (28491/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [96, 107, 40, 46, 60, 109, 11], ⟨468, true, (164037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [97, 108, 41, 47, 71, 69, 101], ⟨678, true, (75313/500000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (75313/500000)⟩, ⟨468, true, (164037/1000000)⟩, ⟨568, true, (28491/100000)⟩, ⟨456, true, (87379/500000)⟩, ⟨157, true, (107291/1000000)⟩, ⟨37, false, (14151/25000)⟩, ⟨169, true, (215987/1000000)⟩, ⟨357, true, (16443/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [76, 104, 27, 121, 67, 40], ⟨357, true, (165967/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [77, 105, 28, 122, 67, 3], ⟨578, true, (191409/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [78, 106, 29, 123, 23, 84, 105], ⟨178, false, (427921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [99, 5, 122, 26, 99], ⟨56, false, (488373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [100, 6, 123, 27, 59, 25], ⟨16, true, (36577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [101, 7, 124, 28, 100, 16], ⟨689, false, (194613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [102, 4, 78, 127, 102], ⟨78, false, (290937/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 7, 126, 34, 132, 67, 125], ⟨236, true, (131017/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (131017/1000000)⟩, ⟨78, false, (290937/500000)⟩, ⟨689, false, (194613/500000)⟩, ⟨16, true, (36577/250000)⟩, ⟨56, false, (488373/1000000)⟩, ⟨178, false, (427921/1000000)⟩, ⟨578, true, (191409/1000000)⟩, ⟨357, true, (165967/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨236, true, (131017/1000000)⟩, ⟨78, false, (290937/500000)⟩, ⟨689, false, (194613/500000)⟩, ⟨16, true, (36577/250000)⟩, ⟨56, false, (488373/1000000)⟩, ⟨178, false, (427921/1000000)⟩, ⟨578, true, (191409/1000000)⟩, ⟨357, true, (165967/1000000)⟩, ⟨678, true, (75313/500000)⟩, ⟨468, true, (164037/1000000)⟩, ⟨568, true, (28491/100000)⟩, ⟨456, true, (87379/500000)⟩, ⟨157, true, (107291/1000000)⟩, ⟨169, true, (215987/1000000)⟩, ⟨134, false, (346909/500000)⟩, ⟨59, true, (158019/1000000)⟩, ⟨28, true, (151021/1000000)⟩, ⟨156, true, (90013/250000)⟩, ⟨489, true, (171981/500000)⟩, ⟨149, true, (78601/250000)⟩, ⟨156, false, (273851/500000)⟩, ⟨289, true, (530671/1000000)⟩, ⟨89, true, (553009/1000000)⟩, ⟨18, true, (166079/500000)⟩, ⟨568, false, (21497/50000)⟩, ⟨56, true, (343343/1000000)⟩, ⟨49, true, (213267/500000)⟩, ⟨25, true, (81057/200000)⟩, ⟨379, true, (75011/500000)⟩, ⟨234, true, (82171/500000)⟩, ⟨14, true, (101731/500000)⟩, ⟨268, true, (132129/1000000)⟩, ⟨146, true, (197347/1000000)⟩, ⟨126, true, (38987/250000)⟩, ⟨47, true, (154943/1000000)⟩, ⟨346, true, (162639/1000000)⟩, ⟨478, true, (78981/500000)⟩, ⟨356, true, (11423/62500)⟩, ⟨279, true, (27649/125000)⟩, ⟨579, true, (96903/1000000)⟩, ⟨179, true, (32101/250000)⟩, ⟨457, true, (53061/500000)⟩, ⟨358, true, (171/1000)⟩, ⟨139, true, (387973/1000000)⟩, ⟨138, true, (302157/1000000)⟩, ⟨247, true, (314501/1000000)⟩, ⟨48, true, (345157/1000000)⟩, ⟨135, true, (708567/1000000)⟩, ⟨249, true, (177767/250000)⟩, ⟨58, true, (743063/1000000)⟩, ⟨167, true, (19999/125000)⟩, ⟨137, true, (376739/1000000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 22, 24, 25, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 47, 48, 51, 52, 53, 59, 62, 65, 66, 67, 70, 72, 73, 74, 76, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 32, 33, 88, 89, 82, 44], ⟨368, true, (58209/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [63, 75, 32, 34, 46, 79, 37], ⟨467, true, (132067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 76, 33, 35, 50, 21, 20], ⟨469, true, (367161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [65, 77, 34, 36, 41, 43, 76], ⟨679, true, (114103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [62, 21, 85, 41, 100, 31, 99], ⟨26, true, (32067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 17, 56, 12, 101, 32, 100], ⟨27, true, (23587/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [63, 18, 84, 47, 52, 55, 29], ⟨78, true, (81211/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [61, 80, 84, 43, 37, 30, 98], ⟨17, true, (157107/1000000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (157107/1000000)⟩, ⟨78, true, (81211/200000)⟩, ⟨27, true, (23587/100000)⟩, ⟨26, true, (32067/250000)⟩, ⟨679, true, (114103/1000000)⟩, ⟨469, true, (367161/1000000)⟩, ⟨467, true, (132067/1000000)⟩, ⟨368, true, (58209/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [62, 81, 85, 44, 34, 30], ⟨79, true, (44903/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [63, 82, 86, 45, 44, 8, 89], ⟨367, true, (110063/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [30, 60, 85, 22, 52, 54, 9], ⟨378, true, (1639/10000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 84, 50, 17, 58, 55, 54], ⟨137, true, (193821/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [64, 85, 51, 18, 29, 86, 25], ⟨167, true, (169269/1000000)⟩⟩, ⟨.polynomial 60, [3, 88], ⟨35, true, (709913/1000000)⟩⟩, ⟨.polynomial 61, [89, 22], ⟨58, true, (187619/250000)⟩⟩, ⟨.polynomial 62, [100, 11], ⟨249, true, (713953/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (713953/1000000)⟩, ⟨58, true, (187619/250000)⟩, ⟨35, true, (709913/1000000)⟩, ⟨167, true, (169269/1000000)⟩, ⟨137, true, (193821/500000)⟩, ⟨378, true, (1639/10000)⟩, ⟨367, true, (110063/1000000)⟩, ⟨79, true, (44903/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 63, [6, 91], ⟨135, true, (709913/1000000)⟩⟩, ⟨.polynomial 64, [12, 110, 105], ⟨24, true, (78567/250000)⟩⟩, ⟨.polynomial 0, [12, 110, 104], ⟨25, true, (42187/100000)⟩⟩, ⟨.polynomial 117, [89, 111, 26], ⟨37, false, (564503/1000000)⟩⟩, ⟨.polynomial 66, [113, 110, 29], ⟨48, true, (350037/1000000)⟩⟩, ⟨.polynomial 109, [55, 12, 98], ⟨49, true, (85511/200000)⟩⟩, ⟨.polynomial 69, [25, 112, 96], ⟨18, true, (83077/250000)⟩⟩, ⟨.polynomial 70, [23, 110, 60], ⟨235, true, (81357/200000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (81357/200000)⟩, ⟨18, true, (83077/250000)⟩, ⟨49, true, (85511/200000)⟩, ⟨48, true, (350037/1000000)⟩, ⟨37, false, (564503/1000000)⟩, ⟨25, true, (42187/100000)⟩, ⟨24, true, (78567/250000)⟩, ⟨135, true, (709913/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 71, [24, 109, 14], ⟨237, true, (1044/3125)⟩⟩, ⟨.polynomial 1, [113, 112, 36], ⟨245, true, (180379/500000)⟩⟩, ⟨.polynomial 72, [114, 111, 24], ⟨247, true, (318067/1000000)⟩⟩, ⟨.polynomial 73, [114, 58, 37], ⟨258, true, (510039/1000000)⟩⟩, ⟨.polynomial 75, [35, 56, 67], ⟨359, true, (103223/250000)⟩⟩, ⟨.polynomial 76, [110, 28, 103], ⟨138, true, (151209/500000)⟩⟩, ⟨.polynomial 77, [111, 110, 43], ⟨139, true, (401987/1000000)⟩⟩, ⟨.polynomial 80, [43, 106, 18], ⟨156, true, (9239/25000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (9239/25000)⟩, ⟨139, true, (401987/1000000)⟩, ⟨138, true, (151209/500000)⟩, ⟨359, true, (103223/250000)⟩, ⟨258, true, (510039/1000000)⟩, ⟨247, true, (318067/1000000)⟩, ⟨245, true, (180379/500000)⟩, ⟨237, true, (1044/3125)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨156, true, (9239/25000)⟩, ⟨139, true, (401987/1000000)⟩, ⟨138, true, (151209/500000)⟩, ⟨359, true, (103223/250000)⟩, ⟨258, true, (510039/1000000)⟩, ⟨247, true, (318067/1000000)⟩, ⟨245, true, (180379/500000)⟩, ⟨237, true, (1044/3125)⟩, ⟨235, true, (81357/200000)⟩, ⟨18, true, (83077/250000)⟩, ⟨49, true, (85511/200000)⟩, ⟨48, true, (350037/1000000)⟩, ⟨37, false, (564503/1000000)⟩, ⟨25, true, (42187/100000)⟩, ⟨24, true, (78567/250000)⟩, ⟨135, true, (709913/1000000)⟩, ⟨249, true, (713953/1000000)⟩, ⟨58, true, (187619/250000)⟩, ⟨35, true, (709913/1000000)⟩, ⟨167, true, (169269/1000000)⟩, ⟨137, true, (193821/500000)⟩, ⟨378, true, (1639/10000)⟩, ⟨367, true, (110063/1000000)⟩, ⟨17, true, (157107/1000000)⟩, ⟨78, true, (81211/200000)⟩, ⟨469, true, (367161/1000000)⟩, ⟨368, true, (58209/500000)⟩, ⟨236, true, (131017/1000000)⟩, ⟨78, false, (290937/500000)⟩, ⟨689, false, (194613/500000)⟩, ⟨56, false, (488373/1000000)⟩, ⟨178, false, (427921/1000000)⟩, ⟨678, true, (75313/500000)⟩, ⟨468, true, (164037/1000000)⟩, ⟨568, true, (28491/100000)⟩, ⟨169, true, (215987/1000000)⟩, ⟨134, false, (346909/500000)⟩, ⟨59, true, (158019/1000000)⟩, ⟨28, true, (151021/1000000)⟩, ⟨489, true, (171981/500000)⟩, ⟨149, true, (78601/250000)⟩, ⟨289, true, (530671/1000000)⟩, ⟨89, true, (553009/1000000)⟩, ⟨568, false, (21497/50000)⟩, ⟨56, true, (343343/1000000)⟩, ⟨379, true, (75011/500000)⟩, ⟨234, true, (82171/500000)⟩, ⟨268, true, (132129/1000000)⟩, ⟨47, true, (154943/1000000)⟩, ⟨356, true, (11423/62500)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 31, 32, 33, 34, 36, 37, 40, 41, 42, 45, 46, 47, 48, 50, 51, 53, 54, 56, 57, 60, 61, 63, 66, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [17, 89, 37, 9, 64], ⟨15, true, (141183/1000000)⟩⟩, ⟨.polynomial 6, [83, 3, 81, 16, 37], ⟨358, true, (86051/500000)⟩⟩, ⟨.polynomial 83, [48, 41, 18, 82, 59], ⟨248, true, (17607/100000)⟩⟩, ⟨.polynomial 84, [84, 42, 83, 43, 60], ⟨148, true, (270481/1000000)⟩⟩, ⟨.polynomial 11, [96, 88, 94, 10, 74], ⟨457, true, (106669/1000000)⟩⟩, ⟨.polynomial 110, [23, 78, 95, 54, 35], ⟨357, true, (169991/1000000)⟩⟩, ⟨.polynomial 85, [96, 40, 23, 79, 36], ⟨578, true, (98583/500000)⟩⟩, ⟨.polynomial 111, [51, 33, 95, 56, 50], ⟨36, true, (132503/1000000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (132503/1000000)⟩, ⟨578, true, (98583/500000)⟩, ⟨357, true, (169991/1000000)⟩, ⟨457, true, (106669/1000000)⟩, ⟨148, true, (270481/1000000)⟩, ⟨248, true, (17607/100000)⟩, ⟨358, true, (86051/500000)⟩, ⟨15, true, (141183/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 86, [52, 80, 96, 8, 51], ⟨16, true, (154207/1000000)⟩⟩, ⟨.polynomial 118, [99, 29, 32, 3, 21], ⟨157, true, (27793/250000)⟩⟩, ⟨.polynomial 88, [58, 81, 34, 85, 63], ⟨79, true, (183989/1000000)⟩⟩, ⟨.polynomial 89, [31, 86, 56, 87, 69], ⟨179, true, (65757/500000)⟩⟩, ⟨.polynomial 112, [7, 83, 87, 5, 65], ⟨579, true, (1557/15625)⟩⟩, ⟨.polynomial 113, [51, 11, 30, 100, 75], ⟨38, true, (59639/500000)⟩⟩, ⟨.polynomial 19, [30, 85, 55, 89, 66], ⟨279, true, (228219/1000000)⟩⟩, ⟨.polynomial 90, [89, 7, 16, 59, 18, 6, 71], ⟨69, true, (259891/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (259891/1000000)⟩, ⟨279, true, (228219/1000000)⟩, ⟨38, true, (59639/500000)⟩, ⟨579, true, (1557/15625)⟩, ⟨179, true, (65757/500000)⟩, ⟨79, true, (183989/1000000)⟩, ⟨157, true, (27793/250000)⟩, ⟨16, true, (154207/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 91, [89, 2, 38, 33, 10, 104, 44], ⟨356, true, (188187/1000000)⟩⟩, ⟨.polynomial 22, [88, 23, 56, 101, 92, 21, 78], ⟨478, true, (162627/1000000)⟩⟩, ⟨.polynomial 93, [89, 104, 57, 101, 93, 65, 71], ⟨269, true, (186643/1000000)⟩⟩, ⟨.polynomial 94, [16, 97, 58, 46, 35, 45, 78], ⟨346, true, (165927/1000000)⟩⟩, ⟨.polynomial 25, [19, 2, 29, 15, 37, 96, 71], ⟨47, true, (158669/1000000)⟩⟩, ⟨.polynomial 96, [115, 21, 29, 12, 34, 100, 89], ⟨126, true, (82779/500000)⟩⟩, ⟨.polynomial 29, [114, 94, 99, 13, 33, 22, 87], ⟨146, true, (2047/10000)⟩⟩, ⟨.polynomial 97, [117, 57, 31, 111, 36, 49, 91], ⟨268, true, (137759/1000000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (137759/1000000)⟩, ⟨146, true, (2047/10000)⟩, ⟨126, true, (82779/500000)⟩, ⟨47, true, (158669/1000000)⟩, ⟨346, true, (165927/1000000)⟩, ⟨269, true, (186643/1000000)⟩, ⟨478, true, (162627/1000000)⟩, ⟨356, true, (188187/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 115, [64, 112, 113, 57, 34, 96, 53], ⟨14, true, (108237/500000)⟩⟩, ⟨.polynomial 116, [105, 6, 22, 103, 112, 50, 54], ⟨234, true, (21799/125000)⟩⟩, ⟨.polynomial 98, [22, 104, 28, 51, 106, 61, 62], ⟨689, true, (112621/500000)⟩⟩, ⟨.polynomial 119, [26, 98, 101, 51, 116, 20, 58], ⟨59, true, (161781/1000000)⟩⟩, ⟨.polynomial 33, [109, 99, 30, 103, 108, 16, 82], ⟨379, true, (150587/1000000)⟩⟩, ⟨.polynomial 34, [73, 100, 102, 71, 119, 2, 79], ⟨67, true, (3289/20000)⟩⟩, ⟨.polynomial 120, [98, 120, 24], ⟨37, false, (560479/1000000)⟩⟩, ⟨.polynomial 99, [10, 20, 106], ⟨49, true, (217829/500000)⟩⟩]
def state44 : List Endpoint := [⟨49, true, (217829/500000)⟩, ⟨37, false, (560479/1000000)⟩, ⟨67, true, (3289/20000)⟩, ⟨379, true, (150587/1000000)⟩, ⟨59, true, (161781/1000000)⟩, ⟨689, true, (112621/500000)⟩, ⟨234, true, (21799/125000)⟩, ⟨14, true, (108237/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨49, true, (217829/500000)⟩, ⟨37, false, (560479/1000000)⟩, ⟨67, true, (3289/20000)⟩, ⟨379, true, (150587/1000000)⟩, ⟨59, true, (161781/1000000)⟩, ⟨689, true, (112621/500000)⟩, ⟨234, true, (21799/125000)⟩, ⟨14, true, (108237/500000)⟩, ⟨268, true, (137759/1000000)⟩, ⟨146, true, (2047/10000)⟩, ⟨126, true, (82779/500000)⟩, ⟨47, true, (158669/1000000)⟩, ⟨346, true, (165927/1000000)⟩, ⟨269, true, (186643/1000000)⟩, ⟨478, true, (162627/1000000)⟩, ⟨356, true, (188187/1000000)⟩, ⟨69, true, (259891/1000000)⟩, ⟨279, true, (228219/1000000)⟩, ⟨579, true, (1557/15625)⟩, ⟨179, true, (65757/500000)⟩, ⟨157, true, (27793/250000)⟩, ⟨16, true, (154207/1000000)⟩, ⟨36, true, (132503/1000000)⟩, ⟨578, true, (98583/500000)⟩, ⟨457, true, (106669/1000000)⟩, ⟨358, true, (86051/500000)⟩, ⟨139, true, (401987/1000000)⟩, ⟨138, true, (151209/500000)⟩, ⟨247, true, (318067/1000000)⟩, ⟨237, true, (1044/3125)⟩, ⟨48, true, (350037/1000000)⟩, ⟨25, true, (42187/100000)⟩, ⟨24, true, (78567/250000)⟩, ⟨135, true, (709913/1000000)⟩, ⟨249, true, (713953/1000000)⟩, ⟨58, true, (187619/250000)⟩, ⟨35, true, (709913/1000000)⟩, ⟨167, true, (169269/1000000)⟩, ⟨137, true, (193821/500000)⟩, ⟨378, true, (1639/10000)⟩, ⟨367, true, (110063/1000000)⟩, ⟨56, false, (488373/1000000)⟩, ⟨678, true, (75313/500000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨145, false, (267999/500000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 30, 33, 34, 37, 39, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 62, 64, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [83, 2, 66], ⟨56, true, (7009/20000)⟩⟩, ⟨.polynomial 100, [0, 59, 82], ⟨568, false, (422833/1000000)⟩⟩, ⟨.polynomial 40, [23, 83, 67], ⟨18, true, (340207/1000000)⟩⟩, ⟨.polynomial 41, [5, 84, 45], ⟨78, true, (102019/250000)⟩⟩, ⟨.polynomial 101, [85, 20, 9], ⟨89, true, (578133/1000000)⟩⟩, ⟨.polynomial 103, [13, 18, 10], ⟨289, true, (137411/250000)⟩⟩, ⟨.polynomial 104, [55, 21, 78], ⟨156, false, (542283/1000000)⟩⟩, ⟨.polynomial 50, [31, 76, 27], ⟨145, true, (310841/1000000)⟩⟩]
def state45 : List Endpoint := [⟨145, true, (310841/1000000)⟩, ⟨156, false, (542283/1000000)⟩, ⟨289, true, (137411/250000)⟩, ⟨89, true, (578133/1000000)⟩, ⟨78, true, (102019/250000)⟩, ⟨18, true, (340207/1000000)⟩, ⟨568, false, (422833/1000000)⟩, ⟨56, true, (7009/20000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 105, [77, 76, 27], ⟨149, true, (158757/500000)⟩⟩, ⟨.polynomial 51, [23, 77, 73], ⟨489, true, (348627/1000000)⟩⟩, ⟨.polynomial 52, [30, 76, 47], ⟨156, true, (373441/1000000)⟩⟩, ⟨.polynomial 53, [34, 29, 75], ⟨589, true, (194907/500000)⟩⟩, ⟨.polynomial 54, [44, 71], ⟨28, true, (152431/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (689159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 29, 13, 36, 96, 40, 81], ⟨169, true, (224497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [16, 55, 17, 37, 100, 90, 39], ⟨456, true, (7089/40000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (7089/40000)⟩, ⟨169, true, (224497/1000000)⟩, ⟨134, false, (689159/1000000)⟩, ⟨28, true, (152431/1000000)⟩, ⟨589, true, (194907/500000)⟩, ⟨156, true, (373441/1000000)⟩, ⟨489, true, (348627/1000000)⟩, ⟨149, true, (158757/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [17, 56, 18, 38, 51, 41, 39], ⟨568, true, (72901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 88, 33, 39, 47, 90, 7], ⟨468, true, (84009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [78, 89, 34, 40, 14, 57, 82], ⟨678, true, (38743/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [60, 85, 21, 102, 55, 34], ⟨357, true, (171023/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [61, 86, 22, 103, 55, 3], ⟨578, true, (198441/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [62, 87, 23, 104, 18, 65, 86], ⟨178, false, (2611/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [80, 5, 103, 21, 80], ⟨56, false, (481679/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [81, 6, 104, 22, 80, 11], ⟨689, false, (76197/200000)⟩⟩]
def state47 : List Endpoint := [⟨689, false, (76197/200000)⟩, ⟨56, false, (481679/1000000)⟩, ⟨178, false, (2611/6250)⟩, ⟨578, true, (198441/1000000)⟩, ⟨357, true, (171023/1000000)⟩, ⟨678, true, (38743/250000)⟩, ⟨468, true, (84009/500000)⟩, ⟨568, true, (72901/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [82, 3, 20, 107, 82], ⟨78, false, (287421/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 106, 27, 112, 54, 105], ⟨236, true, (66001/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 35, 36, 105, 106, 99, 53], ⟨368, true, (116447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [80, 92, 35, 37, 55, 96, 41], ⟨467, true, (16783/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 93, 36, 38, 62, 19, 18], ⟨469, true, (370933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 94, 37, 39, 46, 48, 93], ⟨679, true, (115731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [79, 19, 102, 45, 117, 61, 116], ⟨26, true, (130141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [80, 51, 69, 11, 118, 62, 117], ⟨27, true, (61953/250000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (61953/250000)⟩, ⟨26, true, (130141/1000000)⟩, ⟨679, true, (115731/1000000)⟩, ⟨469, true, (370933/1000000)⟩, ⟨467, true, (16783/125000)⟩, ⟨368, true, (116447/1000000)⟩, ⟨236, true, (66001/500000)⟩, ⟨78, false, (287421/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [80, 52, 101, 56, 62, 67, 29], ⟨78, true, (41343/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 97, 101, 47, 40, 30, 115], ⟨17, true, (160969/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [79, 98, 102, 48, 34, 29], ⟨79, true, (46473/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [80, 99, 103, 49, 47, 8, 106], ⟨367, true, (110671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [29, 73, 102, 56, 61, 63, 9], ⟨378, true, (10357/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 101, 55, 16, 70, 64, 63], ⟨137, true, (98329/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [81, 102, 56, 17, 27, 103, 23], ⟨167, true, (87629/500000)⟩⟩, ⟨.polynomial 60, [3, 105], ⟨35, true, (710521/1000000)⟩⟩]
def state49 : List Endpoint := [⟨35, true, (710521/1000000)⟩, ⟨167, true, (87629/500000)⟩, ⟨137, true, (98329/250000)⟩, ⟨378, true, (10357/62500)⟩, ⟨367, true, (110671/1000000)⟩, ⟨79, true, (46473/250000)⟩, ⟨17, true, (160969/1000000)⟩, ⟨78, true, (41343/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨35, true, (710521/1000000)⟩, ⟨167, true, (87629/500000)⟩, ⟨137, true, (98329/250000)⟩, ⟨378, true, (10357/62500)⟩, ⟨367, true, (110671/1000000)⟩, ⟨79, true, (46473/250000)⟩, ⟨17, true, (160969/1000000)⟩, ⟨78, true, (41343/100000)⟩, ⟨27, true, (61953/250000)⟩, ⟨26, true, (130141/1000000)⟩, ⟨679, true, (115731/1000000)⟩, ⟨469, true, (370933/1000000)⟩, ⟨467, true, (16783/125000)⟩, ⟨368, true, (116447/1000000)⟩, ⟨236, true, (66001/500000)⟩, ⟨78, false, (287421/500000)⟩, ⟨689, false, (76197/200000)⟩, ⟨56, false, (481679/1000000)⟩, ⟨178, false, (2611/6250)⟩, ⟨357, true, (171023/1000000)⟩, ⟨678, true, (38743/250000)⟩, ⟨468, true, (84009/500000)⟩, ⟨568, true, (72901/250000)⟩, ⟨456, true, (7089/40000)⟩, ⟨169, true, (224497/1000000)⟩, ⟨134, false, (689159/1000000)⟩, ⟨28, true, (152431/1000000)⟩, ⟨489, true, (348627/1000000)⟩, ⟨149, true, (158757/500000)⟩, ⟨289, true, (137411/250000)⟩, ⟨89, true, (578133/1000000)⟩, ⟨18, true, (340207/1000000)⟩, ⟨568, false, (422833/1000000)⟩, ⟨56, true, (7009/20000)⟩, ⟨379, true, (150587/1000000)⟩, ⟨59, true, (161781/1000000)⟩, ⟨234, true, (21799/125000)⟩, ⟨268, true, (137759/1000000)⟩, ⟨47, true, (158669/1000000)⟩, ⟨356, true, (188187/1000000)⟩, ⟨579, true, (1557/15625)⟩, ⟨157, true, (27793/250000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (232001/500000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 35, 37, 38, 39, 43, 44, 46, 48, 51, 55, 58, 60, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [64, 20], ⟨58, true, (377411/500000)⟩⟩, ⟨.polynomial 62, [75, 11], ⟨249, true, (715581/1000000)⟩⟩, ⟨.polynomial 63, [6, 66], ⟨135, true, (710521/1000000)⟩⟩, ⟨.polynomial 64, [12, 85, 80], ⟨24, true, (316141/1000000)⟩⟩, ⟨.polynomial 0, [12, 85, 79], ⟨25, true, (108453/250000)⟩⟩, ⟨.polynomial 117, [64, 86, 24], ⟨37, false, (559447/1000000)⟩⟩, ⟨.polynomial 66, [88, 85, 27], ⟨48, true, (177009/500000)⟩⟩, ⟨.polynomial 109, [45, 12, 73], ⟨49, true, (437561/1000000)⟩⟩]
def state50 : List Endpoint := [⟨49, true, (437561/1000000)⟩, ⟨48, true, (177009/500000)⟩, ⟨37, false, (559447/1000000)⟩, ⟨25, true, (108453/250000)⟩, ⟨24, true, (316141/1000000)⟩, ⟨135, true, (710521/1000000)⟩, ⟨249, true, (715581/1000000)⟩, ⟨58, true, (377411/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 70, [22, 84, 47], ⟨235, true, (413189/1000000)⟩⟩, ⟨.polynomial 71, [23, 83, 13], ⟨237, true, (335673/1000000)⟩⟩, ⟨.polynomial 1, [87, 86, 33], ⟨245, true, (14529/40000)⟩⟩, ⟨.polynomial 72, [88, 85, 23], ⟨247, true, (40033/125000)⟩⟩, ⟨.polynomial 73, [88, 49, 34], ⟨258, true, (522363/1000000)⟩⟩, ⟨.polynomial 75, [32, 47, 53], ⟨359, true, (210629/500000)⟩⟩, ⟨.polynomial 76, [84, 27, 77], ⟨138, true, (302447/1000000)⟩⟩, ⟨.polynomial 77, [85, 84, 39], ⟨139, true, (410497/1000000)⟩⟩]
def state51 : List Endpoint := [⟨139, true, (410497/1000000)⟩, ⟨138, true, (302447/1000000)⟩, ⟨359, true, (210629/500000)⟩, ⟨258, true, (522363/1000000)⟩, ⟨247, true, (40033/125000)⟩, ⟨245, true, (14529/40000)⟩, ⟨237, true, (335673/1000000)⟩, ⟨235, true, (413189/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [57, 80, 17], ⟨156, true, (37943/100000)⟩⟩, ⟨.polynomial 5, [16, 97, 52, 48, 72], ⟨15, true, (18071/125000)⟩⟩, ⟨.polynomial 6, [91, 3, 89, 15, 43], ⟨358, true, (34671/200000)⟩⟩, ⟨.polynomial 83, [55, 46, 17, 90, 67], ⟨248, true, (45601/250000)⟩⟩, ⟨.polynomial 84, [92, 47, 91, 48, 68], ⟨148, true, (68499/250000)⟩⟩, ⟨.polynomial 11, [104, 96, 102, 10, 82], ⟨457, true, (53517/500000)⟩⟩, ⟨.polynomial 110, [22, 86, 103, 61, 39], ⟨357, true, (173517/1000000)⟩⟩, ⟨.polynomial 85, [104, 45, 22, 87, 40], ⟨578, true, (101019/500000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (101019/500000)⟩, ⟨357, true, (173517/1000000)⟩, ⟨457, true, (53517/500000)⟩, ⟨148, true, (68499/250000)⟩, ⟨248, true, (45601/250000)⟩, ⟨358, true, (34671/200000)⟩, ⟨15, true, (18071/125000)⟩, ⟨156, true, (37943/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 111, [57, 37, 103, 63, 56], ⟨36, true, (137903/1000000)⟩⟩, ⟨.polynomial 86, [58, 88, 104, 8, 57], ⟨16, true, (160533/1000000)⟩⟩, ⟨.polynomial 118, [107, 28, 32, 3, 20], ⟨157, true, (28827/250000)⟩⟩, ⟨.polynomial 88, [65, 89, 34, 93, 72], ⟨79, true, (18763/100000)⟩⟩, ⟨.polynomial 89, [30, 94, 62, 95, 77], ⟨179, true, (1663/12500)⟩⟩, ⟨.polynomial 112, [7, 91, 95, 5, 74], ⟨579, true, (20273/200000)⟩⟩, ⟨.polynomial 113, [56, 11, 29, 108, 83], ⟨38, true, (120321/1000000)⟩⟩, ⟨.polynomial 19, [29, 93, 60, 97, 75], ⟨279, true, (57999/250000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (57999/250000)⟩, ⟨38, true, (120321/1000000)⟩, ⟨579, true, (20273/200000)⟩, ⟨179, true, (1663/12500)⟩, ⟨79, true, (18763/100000)⟩, ⟨157, true, (28827/250000)⟩, ⟨16, true, (160533/1000000)⟩, ⟨36, true, (137903/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 90, [97, 7, 16, 65, 18, 6, 79], ⟨69, true, (54479/200000)⟩⟩, ⟨.polynomial 91, [97, 2, 37, 32, 10, 112, 48], ⟨356, true, (192859/1000000)⟩⟩, ⟨.polynomial 22, [96, 23, 61, 109, 100, 21, 86], ⟨478, true, (10327/62500)⟩⟩, ⟨.polynomial 93, [97, 112, 62, 109, 101, 72, 80], ⟨269, true, (190019/1000000)⟩⟩, ⟨.polynomial 94, [16, 105, 63, 50, 34, 49, 86], ⟨346, true, (8397/50000)⟩⟩, ⟨.polynomial 25, [19, 2, 68, 15, 36, 104, 80], ⟨47, true, (161513/1000000)⟩⟩, ⟨.polynomial 96, [123, 21, 29, 12, 33, 108, 97], ⟨126, true, (86197/500000)⟩⟩, ⟨.polynomial 29, [122, 102, 107, 13, 32, 22, 95], ⟨146, true, (211111/1000000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (211111/1000000)⟩, ⟨126, true, (86197/500000)⟩, ⟨47, true, (161513/1000000)⟩, ⟨346, true, (8397/50000)⟩, ⟨269, true, (190019/1000000)⟩, ⟨478, true, (10327/62500)⟩, ⟨356, true, (192859/1000000)⟩, ⟨69, true, (54479/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 97, [125, 62, 31, 119, 35, 53, 99], ⟨268, true, (70471/500000)⟩⟩, ⟨.polynomial 115, [69, 120, 121, 62, 33, 104, 57], ⟨14, true, (22533/100000)⟩⟩, ⟨.polynomial 116, [113, 6, 22, 111, 120, 53, 58], ⟨234, true, (11341/62500)⟩⟩, ⟨.polynomial 98, [22, 112, 28, 54, 114, 67, 68], ⟨689, true, (230059/1000000)⟩⟩, ⟨.polynomial 119, [26, 106, 109, 51, 124, 20, 62], ⟨59, true, (42299/250000)⟩⟩, ⟨.polynomial 33, [117, 107, 30, 111, 116, 16, 91], ⟨379, true, (2357/15625)⟩⟩, ⟨.polynomial 34, [79, 108, 110, 76, 127, 2, 88], ⟨67, true, (84941/500000)⟩⟩, ⟨.polynomial 120, [106, 128, 24], ⟨37, false, (556953/1000000)⟩⟩]
def state55 : List Endpoint := [⟨37, false, (556953/1000000)⟩, ⟨67, true, (84941/500000)⟩, ⟨379, true, (2357/15625)⟩, ⟨59, true, (42299/250000)⟩, ⟨689, true, (230059/1000000)⟩, ⟨234, true, (11341/62500)⟩, ⟨14, true, (22533/100000)⟩, ⟨268, true, (70471/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨37, false, (556953/1000000)⟩, ⟨67, true, (84941/500000)⟩, ⟨379, true, (2357/15625)⟩, ⟨59, true, (42299/250000)⟩, ⟨689, true, (230059/1000000)⟩, ⟨234, true, (11341/62500)⟩, ⟨14, true, (22533/100000)⟩, ⟨268, true, (70471/500000)⟩, ⟨146, true, (211111/1000000)⟩, ⟨126, true, (86197/500000)⟩, ⟨47, true, (161513/1000000)⟩, ⟨346, true, (8397/50000)⟩, ⟨269, true, (190019/1000000)⟩, ⟨478, true, (10327/62500)⟩, ⟨356, true, (192859/1000000)⟩, ⟨69, true, (54479/200000)⟩, ⟨279, true, (57999/250000)⟩, ⟨579, true, (20273/200000)⟩, ⟨179, true, (1663/12500)⟩, ⟨79, true, (18763/100000)⟩, ⟨157, true, (28827/250000)⟩, ⟨16, true, (160533/1000000)⟩, ⟨36, true, (137903/1000000)⟩, ⟨578, true, (101019/500000)⟩, ⟨457, true, (53517/500000)⟩, ⟨358, true, (34671/200000)⟩, ⟨139, true, (410497/1000000)⟩, ⟨138, true, (302447/1000000)⟩, ⟨247, true, (40033/125000)⟩, ⟨237, true, (335673/1000000)⟩, ⟨48, true, (177009/500000)⟩, ⟨25, true, (108453/250000)⟩, ⟨24, true, (316141/1000000)⟩, ⟨135, true, (710521/1000000)⟩, ⟨249, true, (715581/1000000)⟩, ⟨58, true, (377411/500000)⟩, ⟨35, true, (710521/1000000)⟩, ⟨167, true, (87629/500000)⟩, ⟨137, true, (98329/250000)⟩, ⟨378, true, (10357/62500)⟩, ⟨367, true, (110671/1000000)⟩, ⟨56, false, (481679/1000000)⟩, ⟨678, true, (38743/250000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨124, false, (416971156659431/502000000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 29, 32, 33, 36, 38, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 65, 68, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 99, [10, 19, 67], ⟨49, true, (442143/1000000)⟩⟩, ⟨.polynomial 38, [82, 2, 66], ⟨56, true, (177941/500000)⟩⟩, ⟨.polynomial 100, [0, 59, 81], ⟨568, false, (417401/1000000)⟩⟩, ⟨.polynomial 40, [24, 82, 67], ⟨18, true, (346533/1000000)⟩⟩, ⟨.polynomial 41, [5, 83, 46], ⟨78, true, (208927/500000)⟩⟩, ⟨.polynomial 101, [84, 20, 9], ⟨89, true, (297727/500000)⟩⟩, ⟨.polynomial 103, [13, 18, 10], ⟨289, true, (28051/50000)⟩⟩, ⟨.polynomial 121, [18, 78, 15], ⟨134, true, (472051/1000000)⟩⟩]
def state56 : List Endpoint := [⟨134, true, (472051/1000000)⟩, ⟨289, true, (28051/50000)⟩, ⟨89, true, (297727/500000)⟩, ⟨78, true, (208927/500000)⟩, ⟨18, true, (346533/1000000)⟩, ⟨568, false, (417401/1000000)⟩, ⟨56, true, (177941/500000)⟩, ⟨49, true, (442143/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 104, [56, 22, 79], ⟨156, false, (537611/1000000)⟩⟩, ⟨.polynomial 50, [33, 77, 29], ⟨145, true, (157671/500000)⟩⟩, ⟨.polynomial 105, [78, 77, 28], ⟨149, true, (997/3125)⟩⟩, ⟨.polynomial 51, [24, 78, 74], ⟨489, true, (5488/15625)⟩⟩, ⟨.polynomial 52, [32, 77, 49], ⟨156, true, (191783/500000)⟩⟩, ⟨.polynomial 53, [36, 30, 76], ⟨589, true, (396403/1000000)⟩⟩, ⟨.polynomial 54, [46, 72], ⟨28, true, (7667/50000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (342329/500000)⟩⟩]
def state57 : List Endpoint := [⟨134, false, (342329/500000)⟩, ⟨28, true, (7667/50000)⟩, ⟨589, true, (396403/1000000)⟩, ⟨156, true, (191783/500000)⟩, ⟨489, true, (5488/15625)⟩, ⟨149, true, (997/3125)⟩, ⟨145, true, (157671/500000)⟩, ⟨156, false, (537611/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 30, 14, 38, 96, 42, 82], ⟨169, true, (230213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 57, 18, 39, 100, 90, 41], ⟨456, true, (44703/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [18, 58, 19, 40, 53, 43, 41], ⟨568, true, (295999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [78, 89, 34, 41, 49, 91, 7], ⟨468, true, (85379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [79, 90, 35, 42, 15, 59, 83], ⟨678, true, (31589/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [62, 86, 22, 102, 57, 35], ⟨357, true, (174419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [63, 87, 23, 103, 57, 3], ⟨578, true, (101443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [80, 4, 102, 21, 80], ⟨56, false, (119321/250000)⟩⟩]
def state58 : List Endpoint := [⟨56, false, (119321/250000)⟩, ⟨578, true, (101443/500000)⟩, ⟨357, true, (174419/1000000)⟩, ⟨678, true, (31589/200000)⟩, ⟨468, true, (85379/500000)⟩, ⟨568, true, (295999/1000000)⟩, ⟨456, true, (44703/250000)⟩, ⟨169, true, (230213/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [81, 5, 103, 22, 80, 10], ⟨689, false, (187423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [82, 2, 20, 106, 82], ⟨78, false, (570397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 105, 27, 111, 55, 104], ⟨236, true, (66283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 35, 36, 104, 105, 99, 54], ⟨368, true, (2329/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [80, 92, 35, 37, 56, 96, 41], ⟨467, true, (135699/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [81, 93, 36, 38, 63, 18, 17], ⟨469, true, (186489/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 94, 37, 39, 46, 48, 93], ⟨679, true, (116607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [79, 18, 102, 45, 116, 62, 115], ⟨26, true, (13149/100000)⟩⟩]
def state59 : List Endpoint := [⟨26, true, (13149/100000)⟩, ⟨679, true, (116607/1000000)⟩, ⟨469, true, (186489/500000)⟩, ⟨467, true, (135699/1000000)⟩, ⟨368, true, (2329/20000)⟩, ⟨236, true, (66283/500000)⟩, ⟨78, false, (570397/1000000)⟩, ⟨689, false, (187423/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [80, 52, 70, 10, 117, 63, 116], ⟨27, true, (127891/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 96, 100, 46, 39, 29, 113], ⟨17, true, (163753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [79, 97, 101, 47, 33, 28], ⟨79, true, (190257/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [26, 72, 100, 55, 60, 62, 7], ⟨378, true, (6687/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 99, 53, 13, 69, 63, 62], ⟨137, true, (396841/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 100, 54, 14, 51, 9, 107], ⟨367, true, (111389/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [81, 101, 55, 15, 25, 102, 21], ⟨167, true, (179493/1000000)⟩⟩, ⟨.polynomial 60, [1, 104], ⟨35, true, (711239/1000000)⟩⟩]
def state60 : List Endpoint := [⟨35, true, (711239/1000000)⟩, ⟨167, true, (179493/1000000)⟩, ⟨367, true, (111389/1000000)⟩, ⟨137, true, (396841/1000000)⟩, ⟨378, true, (6687/40000)⟩, ⟨79, true, (190257/1000000)⟩, ⟨17, true, (163753/1000000)⟩, ⟨27, true, (127891/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨35, true, (711239/1000000)⟩, ⟨167, true, (179493/1000000)⟩, ⟨367, true, (111389/1000000)⟩, ⟨137, true, (396841/1000000)⟩, ⟨378, true, (6687/40000)⟩, ⟨79, true, (190257/1000000)⟩, ⟨17, true, (163753/1000000)⟩, ⟨27, true, (127891/500000)⟩, ⟨26, true, (13149/100000)⟩, ⟨679, true, (116607/1000000)⟩, ⟨469, true, (186489/500000)⟩, ⟨467, true, (135699/1000000)⟩, ⟨368, true, (2329/20000)⟩, ⟨236, true, (66283/500000)⟩, ⟨78, false, (570397/1000000)⟩, ⟨689, false, (187423/500000)⟩, ⟨56, false, (119321/250000)⟩, ⟨357, true, (174419/1000000)⟩, ⟨678, true, (31589/200000)⟩, ⟨468, true, (85379/500000)⟩, ⟨568, true, (295999/1000000)⟩, ⟨456, true, (44703/250000)⟩, ⟨169, true, (230213/1000000)⟩, ⟨134, false, (342329/500000)⟩, ⟨28, true, (7667/50000)⟩, ⟨489, true, (5488/15625)⟩, ⟨149, true, (997/3125)⟩, ⟨134, true, (472051/1000000)⟩, ⟨289, true, (28051/50000)⟩, ⟨89, true, (297727/500000)⟩, ⟨18, true, (346533/1000000)⟩, ⟨568, false, (417401/1000000)⟩, ⟨56, true, (177941/500000)⟩, ⟨67, true, (84941/500000)⟩, ⟨379, true, (2357/15625)⟩, ⟨59, true, (42299/250000)⟩, ⟨234, true, (11341/62500)⟩, ⟨268, true, (70471/500000)⟩, ⟨47, true, (161513/1000000)⟩, ⟨356, true, (192859/1000000)⟩, ⟨579, true, (20273/200000)⟩, ⟨157, true, (28827/250000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (18151497064007/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38, 41, 42, 43, 45, 47, 50, 54, 57, 60, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [63, 18], ⟨58, true, (151559/200000)⟩⟩, ⟨.polynomial 62, [73, 10], ⟨249, true, (716457/1000000)⟩⟩, ⟨.polynomial 63, [4, 65], ⟨135, true, (711239/1000000)⟩⟩, ⟨.polynomial 64, [11, 83, 78], ⟨24, true, (31749/100000)⟩⟩, ⟨.polynomial 0, [11, 83, 77], ⟨25, true, (220891/500000)⟩⟩, ⟨.polynomial 117, [63, 84, 22], ⟨37, false, (556051/1000000)⟩⟩, ⟨.polynomial 66, [86, 83, 25], ⟨48, true, (178379/500000)⟩⟩, ⟨.polynomial 109, [45, 12, 72], ⟨49, true, (44477/100000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (44477/100000)⟩, ⟨48, true, (178379/500000)⟩, ⟨37, false, (556051/1000000)⟩, ⟨25, true, (220891/500000)⟩, ⟨24, true, (31749/100000)⟩, ⟨135, true, (711239/1000000)⟩, ⟨249, true, (716457/1000000)⟩, ⟨58, true, (151559/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 122, [41, 85, 26], ⟨78, true, (420827/1000000)⟩⟩, ⟨.polynomial 70, [22, 83, 48], ⟨235, true, (16737/40000)⟩⟩, ⟨.polynomial 71, [23, 82, 12], ⟨237, true, (67391/200000)⟩⟩, ⟨.polynomial 1, [86, 85, 32], ⟨245, true, (91203/250000)⟩⟩, ⟨.polynomial 72, [87, 84, 23], ⟨247, true, (321699/1000000)⟩⟩, ⟨.polynomial 73, [87, 50, 33], ⟨258, true, (529941/1000000)⟩⟩, ⟨.polynomial 75, [31, 48, 54], ⟨359, true, (53329/125000)⟩⟩, ⟨.polynomial 76, [84, 27, 77], ⟨138, true, (6049/20000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (6049/20000)⟩, ⟨359, true, (53329/125000)⟩, ⟨258, true, (529941/1000000)⟩, ⟨247, true, (321699/1000000)⟩, ⟨245, true, (91203/250000)⟩, ⟨237, true, (67391/200000)⟩, ⟨235, true, (16737/40000)⟩, ⟨78, true, (420827/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 77, [85, 84, 38], ⟨139, true, (416213/1000000)⟩⟩, ⟨.polynomial 80, [58, 80, 18], ⟨156, true, (387801/1000000)⟩⟩, ⟨.polynomial 5, [17, 96, 53, 48, 72], ⟨15, true, (29807/200000)⟩⟩, ⟨.polynomial 6, [90, 3, 89, 16, 42], ⟨358, true, (174593/1000000)⟩⟩, ⟨.polynomial 83, [56, 45, 18, 90, 68], ⟨248, true, (7469/40000)⟩⟩, ⟨.polynomial 84, [48, 46, 91, 47, 69], ⟨148, true, (13999/50000)⟩⟩, ⟨.polynomial 11, [103, 95, 101, 10, 82], ⟨457, true, (26817/250000)⟩⟩, ⟨.polynomial 110, [23, 86, 102, 62, 39], ⟨357, true, (35233/200000)⟩⟩]
def state63 : List Endpoint := [⟨357, true, (35233/200000)⟩, ⟨457, true, (26817/250000)⟩, ⟨148, true, (13999/50000)⟩, ⟨248, true, (7469/40000)⟩, ⟨358, true, (174593/1000000)⟩, ⟨15, true, (29807/200000)⟩, ⟨156, true, (387801/1000000)⟩, ⟨139, true, (416213/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 85, [103, 44, 23, 87, 40], ⟨578, true, (102667/500000)⟩⟩, ⟨.polynomial 111, [57, 37, 102, 64, 56], ⟨36, true, (142257/1000000)⟩⟩, ⟨.polynomial 86, [58, 88, 103, 8, 57], ⟨16, true, (82849/500000)⟩⟩, ⟨.polynomial 118, [106, 30, 33, 3, 21], ⟨157, true, (118251/1000000)⟩⟩, ⟨.polynomial 88, [66, 89, 19, 93, 73], ⟨79, true, (47747/250000)⟩⟩, ⟨.polynomial 89, [32, 94, 63, 95, 78], ⟨179, true, (66983/500000)⟩⟩, ⟨.polynomial 112, [7, 91, 95, 5, 75], ⟨579, true, (102523/1000000)⟩⟩, ⟨.polynomial 113, [55, 11, 30, 107, 84], ⟨38, true, (60549/500000)⟩⟩]
def state64 : List Endpoint := [⟨38, true, (60549/500000)⟩, ⟨579, true, (102523/1000000)⟩, ⟨179, true, (66983/500000)⟩, ⟨79, true, (47747/250000)⟩, ⟨157, true, (118251/1000000)⟩, ⟨16, true, (82849/500000)⟩, ⟨36, true, (142257/1000000)⟩, ⟨578, true, (102667/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 19, [30, 93, 60, 97, 76], ⟨279, true, (234243/1000000)⟩⟩, ⟨.polynomial 90, [97, 7, 16, 65, 18, 6, 80], ⟨69, true, (70447/250000)⟩⟩, ⟨.polynomial 91, [97, 2, 36, 33, 10, 111, 48], ⟨356, true, (196451/1000000)⟩⟩, ⟨.polynomial 22, [96, 23, 60, 108, 100, 21, 87], ⟨478, true, (166807/1000000)⟩⟩, ⟨.polynomial 93, [97, 111, 61, 108, 101, 73, 81], ⟨269, true, (95959/500000)⟩⟩, ⟨.polynomial 94, [16, 105, 62, 50, 35, 49, 87], ⟨346, true, (169143/1000000)⟩⟩, ⟨.polynomial 25, [19, 2, 68, 15, 37, 104, 81], ⟨47, true, (81999/500000)⟩⟩, ⟨.polynomial 96, [122, 21, 29, 12, 34, 108, 97], ⟨126, true, (35577/200000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (35577/200000)⟩, ⟨47, true, (81999/500000)⟩, ⟨346, true, (169143/1000000)⟩, ⟨269, true, (95959/500000)⟩, ⟨478, true, (166807/1000000)⟩, ⟨356, true, (196451/1000000)⟩, ⟨69, true, (70447/250000)⟩, ⟨279, true, (234243/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 29, [121, 102, 107, 13, 33, 22, 95], ⟨146, true, (216313/1000000)⟩⟩, ⟨.polynomial 97, [124, 61, 31, 118, 36, 53, 99], ⟨268, true, (71579/500000)⟩⟩, ⟨.polynomial 115, [68, 119, 120, 61, 34, 104, 57], ⟨14, true, (57967/250000)⟩⟩, ⟨.polynomial 116, [113, 6, 22, 111, 119, 53, 58], ⟨234, true, (93239/500000)⟩⟩, ⟨.polynomial 98, [22, 112, 28, 54, 114, 66, 67], ⟨689, true, (46813/200000)⟩⟩, ⟨.polynomial 33, [72, 106, 29, 110, 115, 15, 91], ⟨379, true, (152353/1000000)⟩⟩, ⟨.polynomial 34, [78, 107, 109, 75, 125, 1, 88], ⟨67, true, (86903/500000)⟩⟩, ⟨.polynomial 120, [105, 126, 23], ⟨37, false, (110861/200000)⟩⟩]
def state66 : List Endpoint := [⟨37, false, (110861/200000)⟩, ⟨67, true, (86903/500000)⟩, ⟨379, true, (152353/1000000)⟩, ⟨689, true, (46813/200000)⟩, ⟨234, true, (93239/500000)⟩, ⟨14, true, (57967/250000)⟩, ⟨268, true, (71579/500000)⟩, ⟨146, true, (216313/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨37, false, (110861/200000)⟩, ⟨67, true, (86903/500000)⟩, ⟨379, true, (152353/1000000)⟩, ⟨689, true, (46813/200000)⟩, ⟨234, true, (93239/500000)⟩, ⟨14, true, (57967/250000)⟩, ⟨268, true, (71579/500000)⟩, ⟨146, true, (216313/1000000)⟩, ⟨126, true, (35577/200000)⟩, ⟨47, true, (81999/500000)⟩, ⟨346, true, (169143/1000000)⟩, ⟨478, true, (166807/1000000)⟩, ⟨356, true, (196451/1000000)⟩, ⟨69, true, (70447/250000)⟩, ⟨279, true, (234243/1000000)⟩, ⟨579, true, (102523/1000000)⟩, ⟨179, true, (66983/500000)⟩, ⟨79, true, (47747/250000)⟩, ⟨157, true, (118251/1000000)⟩, ⟨16, true, (82849/500000)⟩, ⟨36, true, (142257/1000000)⟩, ⟨578, true, (102667/500000)⟩, ⟨457, true, (26817/250000)⟩, ⟨358, true, (174593/1000000)⟩, ⟨139, true, (416213/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨247, true, (321699/1000000)⟩, ⟨245, true, (91203/250000)⟩, ⟨237, true, (67391/200000)⟩, ⟨48, true, (178379/500000)⟩, ⟨25, true, (220891/500000)⟩, ⟨24, true, (31749/100000)⟩, ⟨135, true, (711239/1000000)⟩, ⟨249, true, (716457/1000000)⟩, ⟨58, true, (151559/200000)⟩, ⟨35, true, (711239/1000000)⟩, ⟨167, true, (179493/1000000)⟩, ⟨367, true, (111389/1000000)⟩, ⟨137, true, (396841/1000000)⟩, ⟨378, true, (6687/40000)⟩, ⟨27, true, (127891/500000)⟩, ⟨368, true, (2329/20000)⟩, ⟨56, false, (119321/250000)⟩, ⟨678, true, (31589/200000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 28, 31, 32, 35, 36, 37, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 60, 64, 66, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 123, [9, 81, 22], ⟨45, true, (182133/500000)⟩⟩, ⟨.polynomial 99, [10, 18, 68], ⟨49, true, (223993/500000)⟩⟩, ⟨.polynomial 38, [83, 3, 67], ⟨56, true, (179903/500000)⟩⟩, ⟨.polynomial 100, [0, 60, 82], ⟨568, false, (413477/1000000)⟩⟩, ⟨.polynomial 40, [23, 83, 68], ⟨18, true, (175849/500000)⟩⟩, ⟨.polynomial 41, [6, 84, 48], ⟨78, true, (424751/1000000)⟩⟩, ⟨.polynomial 101, [85, 19, 9], ⟨89, true, (608853/1000000)⟩⟩, ⟨.polynomial 121, [17, 78, 14], ⟨134, true, (59807/125000)⟩⟩]
def state67 : List Endpoint := [⟨134, true, (59807/125000)⟩, ⟨89, true, (608853/1000000)⟩, ⟨78, true, (424751/1000000)⟩, ⟨18, true, (175849/500000)⟩, ⟨568, false, (413477/1000000)⟩, ⟨56, true, (179903/500000)⟩, ⟨49, true, (223993/500000)⟩, ⟨45, true, (182133/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 104, [57, 20, 79], ⟨156, false, (534019/1000000)⟩⟩, ⟨.polynomial 50, [31, 77, 27], ⟨145, true, (318519/1000000)⟩⟩, ⟨.polynomial 105, [78, 77, 26], ⟨149, true, (159983/500000)⟩⟩, ⟨.polynomial 51, [22, 78, 74], ⟨489, true, (352807/1000000)⟩⟩, ⟨.polynomial 52, [30, 77, 48], ⟨156, true, (48843/125000)⟩⟩, ⟨.polynomial 53, [34, 28, 76], ⟨589, true, (400857/1000000)⟩⟩, ⟨.polynomial 54, [45, 72], ⟨28, true, (76997/500000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (681481/1000000)⟩⟩]
def state68 : List Endpoint := [⟨134, false, (681481/1000000)⟩, ⟨28, true, (76997/500000)⟩, ⟨589, true, (400857/1000000)⟩, ⟨156, true, (48843/125000)⟩, ⟨489, true, (352807/1000000)⟩, ⟨149, true, (159983/500000)⟩, ⟨145, true, (318519/1000000)⟩, ⟨156, false, (534019/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [78, 91, 97, 56, 15, 43], ⟨457, true, (6729/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 29, 14, 37, 97, 41, 83], ⟨169, true, (14639/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [18, 55, 19, 38, 17, 91, 1], ⟨456, true, (90411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 56, 20, 39, 53, 42, 40], ⟨568, true, (149839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 90, 33, 40, 49, 92, 8], ⟨468, true, (4321/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 91, 34, 41, 15, 60, 84], ⟨678, true, (801/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [64, 87, 23, 103, 57, 34], ⟨357, true, (35373/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [65, 88, 24, 104, 57, 3], ⟨578, true, (206051/1000000)⟩⟩]
def state69 : List Endpoint := [⟨578, true, (206051/1000000)⟩, ⟨357, true, (35373/200000)⟩, ⟨678, true, (801/5000)⟩, ⟨468, true, (4321/25000)⟩, ⟨568, true, (149839/500000)⟩, ⟨456, true, (90411/500000)⟩, ⟨169, true, (14639/62500)⟩, ⟨457, true, (6729/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [66, 89, 25, 105, 19, 69, 88], ⟨178, false, (81291/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [82, 5, 104, 22, 82], ⟨56, false, (94721/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [83, 6, 105, 23, 82, 12], ⟨689, false, (370443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [84, 3, 21, 108, 84], ⟨78, false, (8863/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 107, 29, 112, 56, 106], ⟨236, true, (132997/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [82, 93, 35, 37, 55, 97, 40], ⟨467, true, (136729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [83, 94, 36, 38, 63, 19, 18], ⟨469, true, (374269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [84, 95, 37, 39, 45, 47, 94], ⟨679, true, (58577/500000)⟩⟩]
def state70 : List Endpoint := [⟨679, true, (58577/500000)⟩, ⟨469, true, (374269/1000000)⟩, ⟨467, true, (136729/1000000)⟩, ⟨236, true, (132997/1000000)⟩, ⟨78, false, (8863/15625)⟩, ⟨689, false, (370443/1000000)⟩, ⟨56, false, (94721/200000)⟩, ⟨178, false, (81291/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [81, 19, 103, 44, 116, 62, 115], ⟨26, true, (13239/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [82, 51, 71, 10, 117, 63, 116], ⟨27, true, (130541/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [80, 97, 101, 45, 39, 29, 114], ⟨17, true, (165899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [81, 98, 102, 46, 33, 28], ⟨79, true, (96893/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [27, 72, 101, 54, 59, 61, 77], ⟨378, true, (2631/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [81, 100, 52, 13, 69, 62, 61], ⟨137, true, (24959/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [82, 101, 53, 14, 50, 79, 108], ⟨367, true, (55979/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [83, 102, 54, 15, 26, 103, 21], ⟨167, true, (182533/1000000)⟩⟩]
def state71 : List Endpoint := [⟨167, true, (182533/1000000)⟩, ⟨367, true, (55979/500000)⟩, ⟨137, true, (24959/62500)⟩, ⟨378, true, (2631/15625)⟩, ⟨79, true, (96893/500000)⟩, ⟨17, true, (165899/1000000)⟩, ⟨27, true, (130541/500000)⟩, ⟨26, true, (13239/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨167, true, (182533/1000000)⟩, ⟨367, true, (55979/500000)⟩, ⟨137, true, (24959/62500)⟩, ⟨378, true, (2631/15625)⟩, ⟨79, true, (96893/500000)⟩, ⟨17, true, (165899/1000000)⟩, ⟨27, true, (130541/500000)⟩, ⟨26, true, (13239/100000)⟩, ⟨679, true, (58577/500000)⟩, ⟨469, true, (374269/1000000)⟩, ⟨467, true, (136729/1000000)⟩, ⟨236, true, (132997/1000000)⟩, ⟨78, false, (8863/15625)⟩, ⟨689, false, (370443/1000000)⟩, ⟨56, false, (94721/200000)⟩, ⟨178, false, (81291/200000)⟩, ⟨357, true, (35373/200000)⟩, ⟨678, true, (801/5000)⟩, ⟨468, true, (4321/25000)⟩, ⟨568, true, (149839/500000)⟩, ⟨456, true, (90411/500000)⟩, ⟨169, true, (14639/62500)⟩, ⟨457, true, (6729/62500)⟩, ⟨134, false, (681481/1000000)⟩, ⟨28, true, (76997/500000)⟩, ⟨489, true, (352807/1000000)⟩, ⟨149, true, (159983/500000)⟩, ⟨134, true, (59807/125000)⟩, ⟨89, true, (608853/1000000)⟩, ⟨568, false, (413477/1000000)⟩, ⟨56, true, (179903/500000)⟩, ⟨67, true, (86903/500000)⟩, ⟨379, true, (152353/1000000)⟩, ⟨234, true, (93239/500000)⟩, ⟨14, true, (57967/250000)⟩, ⟨268, true, (71579/500000)⟩, ⟨47, true, (81999/500000)⟩, ⟨478, true, (166807/1000000)⟩, ⟨356, true, (196451/1000000)⟩, ⟨579, true, (102523/1000000)⟩, ⟨157, true, (118251/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 36, 37, 41, 42, 44, 45, 46, 49, 51, 52, 55, 58, 65, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 60, [1, 64], ⟨35, true, (11122/15625)⟩⟩, ⟨.polynomial 61, [65, 18], ⟨58, true, (15201/20000)⟩⟩, ⟨.polynomial 62, [75, 10], ⟨249, true, (179251/250000)⟩⟩, ⟨.polynomial 63, [4, 67], ⟨135, true, (11122/15625)⟩⟩, ⟨.polynomial 64, [11, 85, 80], ⟨24, true, (31839/100000)⟩⟩, ⟨.polynomial 0, [11, 85, 79], ⟨25, true, (223541/500000)⟩⟩, ⟨.polynomial 117, [65, 86, 22], ⟨37, false, (110721/200000)⟩⟩, ⟨.polynomial 124, [43, 87, 29], ⟨45, true, (182331/500000)⟩⟩]
def state72 : List Endpoint := [⟨45, true, (182331/500000)⟩, ⟨37, false, (110721/200000)⟩, ⟨25, true, (223541/500000)⟩, ⟨24, true, (31839/100000)⟩, ⟨135, true, (11122/15625)⟩, ⟨249, true, (179251/250000)⟩, ⟨58, true, (15201/20000)⟩, ⟨35, true, (11122/15625)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 66, [89, 86, 26], ⟨48, true, (8971/25000)⟩⟩, ⟨.polynomial 109, [45, 13, 75], ⟨49, true, (14087/31250)⟩⟩, ⟨.polynomial 122, [41, 88, 27], ⟨78, true, (213503/500000)⟩⟩, ⟨.polynomial 70, [22, 86, 49], ⟨235, true, (26403/62500)⟩⟩, ⟨.polynomial 71, [23, 85, 13], ⟨237, true, (67591/200000)⟩⟩, ⟨.polynomial 1, [89, 88, 33], ⟨245, true, (183411/500000)⟩⟩, ⟨.polynomial 72, [90, 87, 24], ⟨247, true, (322729/1000000)⟩⟩, ⟨.polynomial 73, [90, 50, 34], ⟨258, true, (133959/250000)⟩⟩]
def state73 : List Endpoint := [⟨258, true, (133959/250000)⟩, ⟨247, true, (322729/1000000)⟩, ⟨245, true, (183411/500000)⟩, ⟨237, true, (67591/200000)⟩, ⟨235, true, (26403/62500)⟩, ⟨78, true, (213503/500000)⟩, ⟨49, true, (14087/31250)⟩, ⟨48, true, (8971/25000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 125, [89, 51, 33], ⟨278, true, (198179/500000)⟩⟩, ⟨.polynomial 75, [33, 49, 56], ⟨359, true, (431741/1000000)⟩⟩, ⟨.polynomial 77, [88, 87, 39], ⟨139, true, (6566/15625)⟩⟩, ⟨.polynomial 80, [59, 83, 19], ⟨156, true, (49223/125000)⟩⟩, ⟨.polynomial 6, [92, 61, 91, 16, 43], ⟨358, true, (43871/250000)⟩⟩, ⟨.polynomial 83, [54, 46, 18, 92, 70], ⟨248, true, (37949/200000)⟩⟩, ⟨.polynomial 84, [49, 47, 93, 48, 71], ⟨148, true, (56881/200000)⟩⟩, ⟨.polynomial 11, [15, 97, 103, 9, 84], ⟨457, true, (108019/1000000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (108019/1000000)⟩, ⟨148, true, (56881/200000)⟩, ⟨248, true, (37949/200000)⟩, ⟨358, true, (43871/250000)⟩, ⟨156, true, (49223/125000)⟩, ⟨139, true, (6566/15625)⟩, ⟨359, true, (431741/1000000)⟩, ⟨278, true, (198179/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 110, [23, 88, 104, 62, 38], ⟨357, true, (178351/1000000)⟩⟩, ⟨.polynomial 85, [105, 44, 23, 89, 39], ⟨578, true, (104047/500000)⟩⟩, ⟨.polynomial 111, [56, 68, 104, 64, 55], ⟨36, true, (1819/12500)⟩⟩, ⟨.polynomial 86, [57, 90, 105, 7, 56], ⟨16, true, (84749/500000)⟩⟩, ⟨.polynomial 118, [108, 30, 33, 3, 21], ⟨157, true, (30133/250000)⟩⟩, ⟨.polynomial 126, [34, 66, 18, 96, 44], ⟨47, true, (82893/500000)⟩⟩, ⟨.polynomial 88, [0, 92, 19, 96, 76], ⟨79, true, (12151/62500)⟩⟩, ⟨.polynomial 127, [16, 93, 14, 97, 77], ⟨279, true, (235837/1000000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (235837/1000000)⟩, ⟨79, true, (12151/62500)⟩, ⟨47, true, (82893/500000)⟩, ⟨157, true, (30133/250000)⟩, ⟨16, true, (84749/500000)⟩, ⟨36, true, (1819/12500)⟩, ⟨578, true, (104047/500000)⟩, ⟨357, true, (178351/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 89, [34, 98, 64, 99, 82], ⟨179, true, (67473/500000)⟩⟩, ⟨.polynomial 112, [9, 95, 99, 7, 79], ⟨579, true, (51837/500000)⟩⟩, ⟨.polynomial 113, [58, 13, 32, 111, 88], ⟨38, true, (15209/125000)⟩⟩, ⟨.polynomial 90, [100, 8, 16, 65, 17, 7, 83], ⟨69, true, (288913/1000000)⟩⟩, ⟨.polynomial 91, [100, 1, 37, 34, 11, 114, 48], ⟨356, true, (39841/200000)⟩⟩, ⟨.polynomial 22, [99, 23, 62, 111, 103, 21, 90], ⟨478, true, (168077/1000000)⟩⟩, ⟨.polynomial 93, [100, 114, 63, 111, 104, 73, 84], ⟨269, true, (193161/1000000)⟩⟩, ⟨.polynomial 94, [17, 108, 64, 50, 36, 81, 90], ⟨346, true, (169953/1000000)⟩⟩]
def state76 : List Endpoint := [⟨346, true, (169953/1000000)⟩, ⟨269, true, (193161/1000000)⟩, ⟨478, true, (168077/1000000)⟩, ⟨356, true, (39841/200000)⟩, ⟨69, true, (288913/1000000)⟩, ⟨38, true, (15209/125000)⟩, ⟨579, true, (51837/500000)⟩, ⟨179, true, (67473/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 128, [74, 14, 107, 38, 45, 108, 84], ⟨47, true, (20787/125000)⟩⟩, ⟨.polynomial 96, [124, 21, 29, 13, 35, 111, 100], ⟨126, true, (90959/500000)⟩⟩, ⟨.polynomial 29, [34, 105, 110, 14, 33, 22, 98], ⟨146, true, (220461/1000000)⟩⟩, ⟨.polynomial 97, [126, 62, 31, 121, 37, 85, 102], ⟨268, true, (72389/500000)⟩⟩, ⟨.polynomial 115, [70, 122, 123, 62, 34, 107, 57], ⟨14, true, (29611/125000)⟩⟩, ⟨.polynomial 116, [116, 6, 23, 114, 122, 54, 58], ⟨234, true, (190089/1000000)⟩⟩, ⟨.polynomial 98, [23, 115, 87, 55, 117, 67, 69], ⟨689, true, (236881/1000000)⟩⟩, ⟨.polynomial 33, [74, 109, 88, 113, 118, 14, 94], ⟨379, true, (19199/125000)⟩⟩]
def state77 : List Endpoint := [⟨379, true, (19199/125000)⟩, ⟨689, true, (236881/1000000)⟩, ⟨234, true, (190089/1000000)⟩, ⟨14, true, (29611/125000)⟩, ⟨268, true, (72389/500000)⟩, ⟨146, true, (220461/1000000)⟩, ⟨126, true, (90959/500000)⟩, ⟨47, true, (20787/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨379, true, (19199/125000)⟩, ⟨689, true, (236881/1000000)⟩, ⟨234, true, (190089/1000000)⟩, ⟨14, true, (29611/125000)⟩, ⟨268, true, (72389/500000)⟩, ⟨146, true, (220461/1000000)⟩, ⟨126, true, (90959/500000)⟩, ⟨47, true, (20787/125000)⟩, ⟨346, true, (169953/1000000)⟩, ⟨478, true, (168077/1000000)⟩, ⟨356, true, (39841/200000)⟩, ⟨69, true, (288913/1000000)⟩, ⟨579, true, (51837/500000)⟩, ⟨179, true, (67473/500000)⟩, ⟨279, true, (235837/1000000)⟩, ⟨79, true, (12151/62500)⟩, ⟨157, true, (30133/250000)⟩, ⟨16, true, (84749/500000)⟩, ⟨36, true, (1819/12500)⟩, ⟨578, true, (104047/500000)⟩, ⟨357, true, (178351/1000000)⟩, ⟨457, true, (108019/1000000)⟩, ⟨358, true, (43871/250000)⟩, ⟨139, true, (6566/15625)⟩, ⟨247, true, (322729/1000000)⟩, ⟨245, true, (183411/500000)⟩, ⟨237, true, (67591/200000)⟩, ⟨48, true, (8971/25000)⟩, ⟨25, true, (223541/500000)⟩, ⟨24, true, (31839/100000)⟩, ⟨135, true, (11122/15625)⟩, ⟨249, true, (179251/250000)⟩, ⟨58, true, (15201/20000)⟩, ⟨35, true, (11122/15625)⟩, ⟨167, true, (182533/1000000)⟩, ⟨367, true, (55979/500000)⟩, ⟨137, true, (24959/62500)⟩, ⟨378, true, (2631/15625)⟩, ⟨27, true, (130541/500000)⟩, ⟨56, false, (94721/200000)⟩, ⟨678, true, (801/5000)⟩, ⟨89, true, (608853/1000000)⟩, ⟨56, true, (179903/500000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 29, 33, 34, 35, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 62, 65, 76, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 34, [42, 64, 66, 41, 82, 1, 45], ⟨67, true, (176759/1000000)⟩⟩, ⟨.polynomial 120, [62, 83, 21], ⟨37, false, (552119/1000000)⟩⟩, ⟨.polynomial 123, [9, 84, 23], ⟨45, true, (73463/200000)⟩⟩, ⟨.polynomial 99, [10, 18, 71], ⟨49, true, (28357/62500)⟩⟩, ⟨.polynomial 38, [86, 3, 70], ⟨56, true, (362759/1000000)⟩⟩, ⟨.polynomial 100, [0, 63, 85], ⟨568, false, (102631/250000)⟩⟩, ⟨.polynomial 40, [23, 86, 71], ⟨18, true, (177749/500000)⟩⟩, ⟨.polynomial 41, [6, 87, 47], ⟨78, true, (429959/1000000)⟩⟩]
def state78 : List Endpoint := [⟨78, true, (429959/1000000)⟩, ⟨18, true, (177749/500000)⟩, ⟨568, false, (102631/250000)⟩, ⟨56, true, (362759/1000000)⟩, ⟨49, true, (28357/62500)⟩, ⟨45, true, (73463/200000)⟩, ⟨37, false, (552119/1000000)⟩, ⟨67, true, (176759/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 101, [88, 19, 9], ⟨89, true, (309397/500000)⟩⟩, ⟨.polynomial 121, [17, 81, 14], ⟨134, true, (241707/500000)⟩⟩, ⟨.polynomial 104, [60, 20, 82], ⟨156, false, (106253/200000)⟩⟩, ⟨.polynomial 50, [32, 80, 27], ⟨145, true, (321551/1000000)⟩⟩, ⟨.polynomial 105, [81, 80, 25], ⟨149, true, (160473/500000)⟩⟩, ⟨.polynomial 51, [22, 81, 77], ⟨489, true, (354077/1000000)⟩⟩, ⟨.polynomial 52, [30, 80, 48], ⟨156, true, (79213/200000)⟩⟩, ⟨.polynomial 53, [34, 27, 79], ⟨589, true, (12649/31250)⟩⟩]
def state79 : List Endpoint := [⟨589, true, (12649/31250)⟩, ⟨156, true, (79213/200000)⟩, ⟨489, true, (354077/1000000)⟩, ⟨149, true, (160473/500000)⟩, ⟨145, true, (321551/1000000)⟩, ⟨156, false, (106253/200000)⟩, ⟨134, true, (241707/500000)⟩, ⟨89, true, (309397/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 54, [45, 75], ⟨28, true, (154431/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (678449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [81, 94, 100, 56, 15, 43], ⟨457, true, (108411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [80, 29, 14, 37, 80], ⟨36, false, (130753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 30, 15, 38, 101, 43, 87], ⟨169, true, (4743/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [19, 56, 20, 39, 18, 95, 2], ⟨456, true, (182719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [20, 57, 21, 40, 54, 44, 41], ⟨568, true, (37827/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 94, 34, 41, 50, 96, 9], ⟨468, true, (5451/31250)⟩⟩]
def state80 : List Endpoint := [⟨468, true, (5451/31250)⟩, ⟨568, true, (37827/125000)⟩, ⟨456, true, (182719/1000000)⟩, ⟨169, true, (4743/20000)⟩, ⟨36, false, (130753/500000)⟩, ⟨457, true, (108411/1000000)⟩, ⟨134, false, (678449/1000000)⟩, ⟨28, true, (154431/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 95, 35, 42, 16, 61, 88], ⟨678, true, (161969/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [64, 91, 24, 107, 86, 5], ⟨37, false, (275709/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 92, 25, 108, 59, 36], ⟨357, true, (44723/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 93, 26, 109, 59, 4], ⟨578, true, (208671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [67, 94, 27, 110, 21, 74, 93], ⟨178, false, (402589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [87, 6, 109, 24, 87], ⟨56, false, (470667/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [88, 7, 110, 25, 87, 14], ⟨689, false, (367071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [89, 3, 23, 113, 89], ⟨78, false, (141153/250000)⟩⟩]
def state81 : List Endpoint := [⟨78, false, (141153/250000)⟩, ⟨689, false, (367071/1000000)⟩, ⟨56, false, (470667/1000000)⟩, ⟨178, false, (402589/1000000)⟩, ⟨578, true, (208671/1000000)⟩, ⟨357, true, (44723/250000)⟩, ⟨37, false, (275709/500000)⟩, ⟨678, true, (161969/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 7, 112, 31, 117, 58, 111], ⟨236, true, (133347/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [87, 98, 37, 39, 57, 102, 42], ⟨467, true, (137523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [88, 99, 38, 40, 65, 21, 20], ⟨469, true, (187717/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [89, 100, 39, 41, 49, 48, 99], ⟨679, true, (117607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [86, 21, 108, 46, 121, 64, 120], ⟨26, true, (33247/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [87, 53, 73, 10, 122, 65, 121], ⟨27, true, (264713/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [85, 102, 106, 47, 41, 31, 119], ⟨17, true, (41879/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [86, 103, 107, 48, 35, 30], ⟨79, true, (98329/500000)⟩⟩]
def state82 : List Endpoint := [⟨79, true, (98329/500000)⟩, ⟨17, true, (41879/250000)⟩, ⟨27, true, (264713/1000000)⟩, ⟨26, true, (33247/250000)⟩, ⟨679, true, (117607/1000000)⟩, ⟨469, true, (187717/500000)⟩, ⟨467, true, (137523/1000000)⟩, ⟨236, true, (133347/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨79, true, (98329/500000)⟩, ⟨17, true, (41879/250000)⟩, ⟨27, true, (264713/1000000)⟩, ⟨26, true, (33247/250000)⟩, ⟨679, true, (117607/1000000)⟩, ⟨469, true, (187717/500000)⟩, ⟨467, true, (137523/1000000)⟩, ⟨236, true, (133347/1000000)⟩, ⟨78, false, (141153/250000)⟩, ⟨689, false, (367071/1000000)⟩, ⟨56, false, (470667/1000000)⟩, ⟨178, false, (402589/1000000)⟩, ⟨578, true, (208671/1000000)⟩, ⟨357, true, (44723/250000)⟩, ⟨37, false, (275709/500000)⟩, ⟨678, true, (161969/1000000)⟩, ⟨468, true, (5451/31250)⟩, ⟨568, true, (37827/125000)⟩, ⟨456, true, (182719/1000000)⟩, ⟨169, true, (4743/20000)⟩, ⟨457, true, (108411/1000000)⟩, ⟨134, false, (678449/1000000)⟩, ⟨28, true, (154431/1000000)⟩, ⟨156, true, (79213/200000)⟩, ⟨489, true, (354077/1000000)⟩, ⟨149, true, (160473/500000)⟩, ⟨156, false, (106253/200000)⟩, ⟨134, true, (241707/500000)⟩, ⟨89, true, (309397/500000)⟩, ⟨568, false, (102631/250000)⟩, ⟨56, true, (362759/1000000)⟩, ⟨67, true, (176759/1000000)⟩, ⟨379, true, (19199/125000)⟩, ⟨234, true, (190089/1000000)⟩, ⟨268, true, (72389/500000)⟩, ⟨47, true, (20787/125000)⟩, ⟨478, true, (168077/1000000)⟩, ⟨356, true, (39841/200000)⟩, ⟨579, true, (51837/500000)⟩, ⟨157, true, (30133/250000)⟩, ⟨358, true, (43871/250000)⟩, ⟨139, true, (6566/15625)⟩, ⟨135, true, (11122/15625)⟩, ⟨167, true, (182533/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨347, false, (95432009266853/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 34, 35, 39, 40, 42, 44, 47, 49, 50, 52, 56, 62, 63, 70, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [26, 43, 67, 39, 40, 44, 45], ⟨378, true, (169293/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 66, 39, 13, 43, 45, 42], ⟨137, true, (401217/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 67, 40, 14, 39, 47, 74], ⟨367, true, (28101/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 68, 41, 15, 26, 69, 22], ⟨167, true, (184859/1000000)⟩⟩, ⟨.polynomial 60, [1, 71], ⟨35, true, (356127/500000)⟩⟩, ⟨.polynomial 61, [72, 20], ⟨58, true, (761819/1000000)⟩⟩, ⟨.polynomial 62, [82, 10], ⟨249, true, (717457/1000000)⟩⟩, ⟨.polynomial 63, [4, 74], ⟨135, true, (356127/500000)⟩⟩]
def state83 : List Endpoint := [⟨135, true, (356127/500000)⟩, ⟨249, true, (717457/1000000)⟩, ⟨58, true, (761819/1000000)⟩, ⟨35, true, (356127/500000)⟩, ⟨167, true, (184859/1000000)⟩, ⟨367, true, (28101/250000)⟩, ⟨137, true, (401217/1000000)⟩, ⟨378, true, (169293/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 64, [11, 92, 87], ⟨24, true, (79747/250000)⟩⟩, ⟨.polynomial 0, [11, 92, 86], ⟨25, true, (450713/1000000)⟩⟩, ⟨.polynomial 124, [45, 93, 30], ⟨45, true, (367707/1000000)⟩⟩, ⟨.polynomial 66, [95, 92, 27], ⟨48, true, (22527/62500)⟩⟩, ⟨.polynomial 109, [47, 12, 81], ⟨49, true, (227977/500000)⟩⟩, ⟨.polynomial 122, [44, 94, 28], ⟨78, true, (26983/62500)⟩⟩, ⟨.polynomial 70, [21, 92, 51], ⟨235, true, (26597/62500)⟩⟩, ⟨.polynomial 71, [22, 91, 12], ⟨237, true, (338751/1000000)⟩⟩]
def state84 : List Endpoint := [⟨237, true, (338751/1000000)⟩, ⟨235, true, (26597/62500)⟩, ⟨78, true, (26983/62500)⟩, ⟨49, true, (227977/500000)⟩, ⟨48, true, (22527/62500)⟩, ⟨45, true, (367707/1000000)⟩, ⟨25, true, (450713/1000000)⟩, ⟨24, true, (79747/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 1, [95, 94, 34], ⟨245, true, (368719/1000000)⟩⟩, ⟨.polynomial 72, [96, 93, 23], ⟨247, true, (323523/1000000)⟩⟩, ⟨.polynomial 73, [96, 52, 35], ⟨258, true, (270197/500000)⟩⟩, ⟨.polynomial 125, [95, 53, 34], ⟨278, true, (399747/1000000)⟩⟩, ⟨.polynomial 75, [33, 52, 58], ⟨359, true, (218079/500000)⟩⟩, ⟨.polynomial 77, [94, 93, 40], ⟨139, true, (8463/20000)⟩⟩, ⟨.polynomial 129, [42, 92, 61], ⟨145, true, (321943/1000000)⟩⟩, ⟨.polynomial 80, [62, 90, 19], ⟨156, true, (398391/1000000)⟩⟩]
def state85 : List Endpoint := [⟨156, true, (398391/1000000)⟩, ⟨145, true, (321943/1000000)⟩, ⟨139, true, (8463/20000)⟩, ⟨359, true, (218079/500000)⟩, ⟨278, true, (399747/1000000)⟩, ⟨258, true, (270197/500000)⟩, ⟨247, true, (323523/1000000)⟩, ⟨245, true, (368719/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 6, [99, 68, 98, 16, 45], ⟨358, true, (17633/100000)⟩⟩, ⟨.polynomial 83, [58, 49, 18, 99, 77], ⟨248, true, (23997/125000)⟩⟩, ⟨.polynomial 84, [53, 50, 100, 51, 78], ⟨148, true, (3599/12500)⟩⟩, ⟨.polynomial 110, [22, 94, 110, 64, 37], ⟨357, true, (2814/15625)⟩⟩, ⟨.polynomial 130, [17, 95, 111, 46, 38], ⟨457, true, (108759/1000000)⟩⟩, ⟨.polynomial 85, [112, 46, 23, 96, 39], ⟨578, true, (210323/1000000)⟩⟩, ⟨.polynomial 111, [60, 75, 111, 67, 59], ⟨36, true, (37007/250000)⟩⟩, ⟨.polynomial 86, [61, 97, 112, 7, 60], ⟨16, true, (17243/100000)⟩⟩]
def state86 : List Endpoint := [⟨16, true, (17243/100000)⟩, ⟨36, true, (37007/250000)⟩, ⟨578, true, (210323/1000000)⟩, ⟨457, true, (108759/1000000)⟩, ⟨357, true, (2814/15625)⟩, ⟨148, true, (3599/12500)⟩, ⟨248, true, (23997/125000)⟩, ⟨358, true, (17633/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 118, [115, 30, 33, 4, 46], ⟨157, true, (122379/1000000)⟩⟩, ⟨.polynomial 126, [34, 69, 19, 103, 44], ⟨47, true, (169667/1000000)⟩⟩, ⟨.polynomial 88, [0, 99, 20, 103, 83], ⟨79, true, (98619/500000)⟩⟩, ⟨.polynomial 127, [17, 100, 15, 104, 84], ⟨279, true, (237209/1000000)⟩⟩, ⟨.polynomial 89, [34, 105, 68, 106, 89], ⟨179, true, (33927/250000)⟩⟩, ⟨.polynomial 112, [8, 102, 106, 7, 86], ⟨579, true, (13081/125000)⟩⟩, ⟨.polynomial 113, [60, 13, 32, 118, 95], ⟨38, true, (24427/200000)⟩⟩, ⟨.polynomial 90, [107, 8, 17, 69, 18, 7, 90], ⟨69, true, (147227/500000)⟩⟩]
def state87 : List Endpoint := [⟨69, true, (147227/500000)⟩, ⟨38, true, (24427/200000)⟩, ⟨579, true, (13081/125000)⟩, ⟨179, true, (33927/250000)⟩, ⟨279, true, (237209/1000000)⟩, ⟨79, true, (98619/500000)⟩, ⟨47, true, (169667/1000000)⟩, ⟨157, true, (122379/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨69, true, (147227/500000)⟩, ⟨38, true, (24427/200000)⟩, ⟨579, true, (13081/125000)⟩, ⟨179, true, (33927/250000)⟩, ⟨279, true, (237209/1000000)⟩, ⟨79, true, (98619/500000)⟩, ⟨47, true, (169667/1000000)⟩, ⟨157, true, (122379/1000000)⟩, ⟨16, true, (17243/100000)⟩, ⟨36, true, (37007/250000)⟩, ⟨578, true, (210323/1000000)⟩, ⟨457, true, (108759/1000000)⟩, ⟨357, true, (2814/15625)⟩, ⟨148, true, (3599/12500)⟩, ⟨248, true, (23997/125000)⟩, ⟨358, true, (17633/100000)⟩, ⟨156, true, (398391/1000000)⟩, ⟨145, true, (321943/1000000)⟩, ⟨139, true, (8463/20000)⟩, ⟨258, true, (270197/500000)⟩, ⟨245, true, (368719/1000000)⟩, ⟨237, true, (338751/1000000)⟩, ⟨235, true, (26597/62500)⟩, ⟨49, true, (227977/500000)⟩, ⟨48, true, (22527/62500)⟩, ⟨45, true, (367707/1000000)⟩, ⟨25, true, (450713/1000000)⟩, ⟨24, true, (79747/250000)⟩, ⟨135, true, (356127/500000)⟩, ⟨249, true, (717457/1000000)⟩, ⟨58, true, (761819/1000000)⟩, ⟨35, true, (356127/500000)⟩, ⟨167, true, (184859/1000000)⟩, ⟨367, true, (28101/250000)⟩, ⟨137, true, (401217/1000000)⟩, ⟨378, true, (169293/1000000)⟩, ⟨27, true, (264713/1000000)⟩, ⟨469, true, (187717/500000)⟩, ⟨236, true, (133347/1000000)⟩, ⟨78, false, (141153/250000)⟩, ⟨689, false, (367071/1000000)⟩, ⟨56, false, (470667/1000000)⟩, ⟨678, true, (161969/1000000)⟩, ⟨468, true, (5451/31250)⟩, ⟨568, true, (37827/125000)⟩, ⟨169, true, (4743/20000)⟩, ⟨134, false, (678449/1000000)⟩, ⟨489, true, (354077/1000000)⟩, ⟨149, true, (160473/500000)⟩, ⟨134, true, (241707/500000)⟩, ⟨89, true, (309397/500000)⟩, ⟨56, true, (362759/1000000)⟩, ⟨268, true, (72389/500000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 45, 47, 48, 49, 50, 55, 56, 57, 59, 61, 64, 65, 67, 68, 70, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 91, [75, 1, 33, 30, 12, 89, 39], ⟨356, true, (100723/500000)⟩⟩, ⟨.polynomial 22, [74, 21, 48, 86, 78, 20, 65], ⟨478, true, (169111/1000000)⟩⟩, ⟨.polynomial 93, [75, 89, 49, 86, 79, 54, 60], ⟨269, true, (194109/1000000)⟩⟩, ⟨.polynomial 94, [17, 83, 50, 41, 32, 57, 65], ⟨346, true, (42647/250000)⟩⟩, ⟨.polynomial 96, [98, 20, 26, 12, 30, 85, 74], ⟨126, true, (185003/1000000)⟩⟩, ⟨.polynomial 29, [30, 79, 84, 13, 29, 21, 72], ⟨146, true, (223743/1000000)⟩⟩, ⟨.polynomial 31, [89, 38, 23, 39, 55, 81, 66], ⟨467, true, (138169/1000000)⟩⟩, ⟨.polynomial 97, [101, 51, 29, 96, 33, 61, 77], ⟨268, true, (145973/1000000)⟩⟩]
def state88 : List Endpoint := [⟨268, true, (145973/1000000)⟩, ⟨467, true, (138169/1000000)⟩, ⟨146, true, (223743/1000000)⟩, ⟨126, true, (185003/1000000)⟩, ⟨346, true, (42647/250000)⟩, ⟨269, true, (194109/1000000)⟩, ⟨478, true, (169111/1000000)⟩, ⟨356, true, (100723/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 115, [56, 97, 98, 51, 31, 82, 48], ⟨14, true, (120513/500000)⟩⟩, ⟨.polynomial 116, [91, 6, 23, 89, 97, 46, 49], ⟨234, true, (24117/125000)⟩⟩, ⟨.polynomial 98, [23, 90, 63, 47, 92, 55, 56], ⟨689, true, (119671/500000)⟩⟩, ⟨.polynomial 33, [60, 84, 64, 88, 93, 14, 70], ⟨379, true, (154551/1000000)⟩⟩, ⟨.polynomial 34, [63, 85, 87, 62, 103, 1, 67], ⟨67, true, (17901/100000)⟩⟩, ⟨.polynomial 120, [83, 104, 25], ⟨37, false, (275187/500000)⟩⟩, ⟨.polynomial 36, [23, 1, 47], ⟨37, true, (219721/500000)⟩⟩, ⟨.polynomial 123, [21, 106, 26], ⟨45, true, (185713/500000)⟩⟩]
def state89 : List Endpoint := [⟨45, true, (185713/500000)⟩, ⟨37, true, (219721/500000)⟩, ⟨37, false, (275187/500000)⟩, ⟨67, true, (17901/100000)⟩, ⟨379, true, (154551/1000000)⟩, ⟨689, true, (119671/500000)⟩, ⟨234, true, (24117/125000)⟩, ⟨14, true, (120513/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 99, [22, 21, 93], ⟨49, true, (91981/200000)⟩⟩, ⟨.polynomial 38, [108, 4, 92], ⟨56, true, (36501/100000)⟩⟩, ⟨.polynomial 100, [0, 85, 107], ⟨568, false, (408273/1000000)⟩⟩, ⟨.polynomial 40, [27, 108, 93], ⟨18, true, (35843/100000)⟩⟩, ⟨.polynomial 41, [7, 109, 62], ⟨78, true, (433979/1000000)⟩⟩, ⟨.polynomial 101, [110, 21, 10], ⟨89, true, (156699/250000)⟩⟩, ⟨.polynomial 43, [109, 106, 15], ⟨247, true, (324169/1000000)⟩⟩, ⟨.polynomial 121, [19, 104, 17], ⟨134, true, (487331/1000000)⟩⟩]
def state90 : List Endpoint := [⟨134, true, (487331/1000000)⟩, ⟨247, true, (324169/1000000)⟩, ⟨89, true, (156699/250000)⟩, ⟨78, true, (433979/1000000)⟩, ⟨18, true, (35843/100000)⟩, ⟨568, false, (408273/1000000)⟩, ⟨56, true, (36501/100000)⟩, ⟨49, true, (91981/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 104, [84, 23, 105], ⟨156, false, (8266/15625)⟩⟩, ⟨.polynomial 50, [36, 103, 32], ⟨145, true, (162069/500000)⟩⟩, ⟨.polynomial 105, [104, 103, 29], ⟨149, true, (80427/250000)⟩⟩, ⟨.polynomial 51, [25, 104, 100], ⟨489, true, (355111/1000000)⟩⟩, ⟨.polynomial 52, [35, 103, 60], ⟨156, true, (200119/500000)⟩⟩, ⟨.polynomial 53, [39, 31, 102], ⟨589, true, (407971/1000000)⟩⟩, ⟨.polynomial 54, [57, 98], ⟨28, true, (154721/1000000)⟩⟩, ⟨.polynomial 58, [5], ⟨134, false, (337931/500000)⟩⟩]
def state91 : List Endpoint := [⟨134, false, (337931/500000)⟩, ⟨28, true, (154721/1000000)⟩, ⟨589, true, (407971/1000000)⟩, ⟨156, true, (200119/500000)⟩, ⟨489, true, (355111/1000000)⟩, ⟨149, true, (80427/250000)⟩, ⟨145, true, (162069/500000)⟩, ⟨156, false, (8266/15625)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨134, false, (337931/500000)⟩, ⟨28, true, (154721/1000000)⟩, ⟨589, true, (407971/1000000)⟩, ⟨156, true, (200119/500000)⟩, ⟨489, true, (355111/1000000)⟩, ⟨149, true, (80427/250000)⟩, ⟨156, false, (8266/15625)⟩, ⟨134, true, (487331/1000000)⟩, ⟨247, true, (324169/1000000)⟩, ⟨89, true, (156699/250000)⟩, ⟨78, true, (433979/1000000)⟩, ⟨18, true, (35843/100000)⟩, ⟨568, false, (408273/1000000)⟩, ⟨56, true, (36501/100000)⟩, ⟨49, true, (91981/200000)⟩, ⟨45, true, (185713/500000)⟩, ⟨37, true, (219721/500000)⟩, ⟨37, false, (275187/500000)⟩, ⟨67, true, (17901/100000)⟩, ⟨379, true, (154551/1000000)⟩, ⟨234, true, (24117/125000)⟩, ⟨14, true, (120513/500000)⟩, ⟨268, true, (145973/1000000)⟩, ⟨126, true, (185003/1000000)⟩, ⟨478, true, (169111/1000000)⟩, ⟨356, true, (100723/500000)⟩, ⟨69, true, (147227/500000)⟩, ⟨579, true, (13081/125000)⟩, ⟨179, true, (33927/250000)⟩, ⟨279, true, (237209/1000000)⟩, ⟨47, true, (169667/1000000)⟩, ⟨157, true, (122379/1000000)⟩, ⟨36, true, (37007/250000)⟩, ⟨578, true, (210323/1000000)⟩, ⟨357, true, (2814/15625)⟩, ⟨358, true, (17633/100000)⟩, ⟨139, true, (8463/20000)⟩, ⟨245, true, (368719/1000000)⟩, ⟨237, true, (338751/1000000)⟩, ⟨48, true, (22527/62500)⟩, ⟨25, true, (450713/1000000)⟩, ⟨135, true, (356127/500000)⟩, ⟨249, true, (717457/1000000)⟩, ⟨58, true, (761819/1000000)⟩, ⟨35, true, (356127/500000)⟩, ⟨167, true, (184859/1000000)⟩, ⟨367, true, (28101/250000)⟩, ⟨137, true, (401217/1000000)⟩, ⟨378, true, (169293/1000000)⟩, ⟨27, true, (264713/1000000)⟩, ⟨56, false, (470667/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨158, false, (16159555779/20000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨89, false, (866283/1000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨25, false, (78721649961/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 30, 31, 32, 34, 35, 36, 38, 39, 41, 42, 44, 47, 50, 52, 53, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 59, [41], ⟨345, false, (143873/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [71, 84, 90, 50, 16, 38], ⟨457, true, (54649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [70, 27, 15, 34, 70], ⟨36, false, (128507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 28, 16, 35, 91, 39, 77], ⟨169, true, (239341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [72, 38, 93, 20, 73, 3], ⟨347, false, (189591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [22, 51, 23, 37, 20, 86, 3], ⟨456, true, (1847/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 52, 24, 38, 49, 41, 39], ⟨568, true, (38131/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 85, 33, 39, 46, 87, 11], ⟨468, true, (175673/1000000)⟩⟩]
def state92 : List Endpoint := [⟨468, true, (175673/1000000)⟩, ⟨568, true, (38131/125000)⟩, ⟨456, true, (1847/10000)⟩, ⟨347, false, (189591/500000)⟩, ⟨169, true, (239341/1000000)⟩, ⟨36, false, (128507/500000)⟩, ⟨457, true, (54649/500000)⟩, ⟨345, false, (143873/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 86, 34, 40, 18, 56, 79], ⟨678, true, (10209/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [59, 82, 27, 98, 77, 6], ⟨37, false, (17151/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [60, 83, 28, 99, 54, 35], ⟨357, true, (180539/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [61, 84, 29, 100, 26, 5], ⟨457, true, (54943/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [62, 85, 30, 101, 55, 5], ⟨578, true, (52701/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [63, 86, 31, 102, 24, 67, 85], ⟨178, false, (9987/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 7, 101, 27, 79], ⟨56, false, (93647/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [80, 8, 102, 28, 79, 17], ⟨689, false, (91119/250000)⟩⟩]
def state93 : List Endpoint := [⟨689, false, (91119/250000)⟩, ⟨56, false, (93647/200000)⟩, ⟨178, false, (9987/25000)⟩, ⟨578, true, (52701/250000)⟩, ⟨457, true, (54943/500000)⟩, ⟨357, true, (180539/1000000)⟩, ⟨37, false, (17151/31250)⟩, ⟨678, true, (10209/62500)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 3, 26, 105, 81], ⟨78, false, (562479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 104, 35, 109, 55, 103], ⟨236, true, (2088/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 90, 40, 41, 26, 94, 42], ⟨467, true, (138231/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [80, 91, 41, 42, 61, 24, 23], ⟨469, true, (376353/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [81, 92, 42, 43, 49, 48, 91], ⟨679, true, (4719/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [79, 24, 100, 46, 113, 61, 112], ⟨26, true, (66699/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [80, 53, 69, 11, 114, 62, 113], ⟨27, true, (267287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 94, 98, 47, 44, 34, 111], ⟨17, true, (42203/250000)⟩⟩]
def state94 : List Endpoint := [⟨17, true, (42203/250000)⟩, ⟨27, true, (267287/1000000)⟩, ⟨26, true, (66699/500000)⟩, ⟨679, true, (4719/40000)⟩, ⟨469, true, (376353/1000000)⟩, ⟨467, true, (138231/1000000)⟩, ⟨236, true, (2088/15625)⟩, ⟨78, false, (562479/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨17, true, (42203/250000)⟩, ⟨27, true, (267287/1000000)⟩, ⟨26, true, (66699/500000)⟩, ⟨679, true, (4719/40000)⟩, ⟨469, true, (376353/1000000)⟩, ⟨467, true, (138231/1000000)⟩, ⟨236, true, (2088/15625)⟩, ⟨78, false, (562479/1000000)⟩, ⟨689, false, (91119/250000)⟩, ⟨56, false, (93647/200000)⟩, ⟨178, false, (9987/25000)⟩, ⟨578, true, (52701/250000)⟩, ⟨457, true, (54943/500000)⟩, ⟨357, true, (180539/1000000)⟩, ⟨37, false, (17151/31250)⟩, ⟨678, true, (10209/62500)⟩, ⟨468, true, (175673/1000000)⟩, ⟨568, true, (38131/125000)⟩, ⟨456, true, (1847/10000)⟩, ⟨347, false, (189591/500000)⟩, ⟨169, true, (239341/1000000)⟩, ⟨134, false, (337931/500000)⟩, ⟨28, true, (154721/1000000)⟩, ⟨156, true, (200119/500000)⟩, ⟨489, true, (355111/1000000)⟩, ⟨149, true, (80427/250000)⟩, ⟨156, false, (8266/15625)⟩, ⟨134, true, (487331/1000000)⟩, ⟨89, true, (156699/250000)⟩, ⟨568, false, (408273/1000000)⟩, ⟨56, true, (36501/100000)⟩, ⟨49, true, (91981/200000)⟩, ⟨67, true, (17901/100000)⟩, ⟨379, true, (154551/1000000)⟩, ⟨234, true, (24117/125000)⟩, ⟨268, true, (145973/1000000)⟩, ⟨478, true, (169111/1000000)⟩, ⟨356, true, (100723/500000)⟩, ⟨579, true, (13081/125000)⟩, ⟨47, true, (169667/1000000)⟩, ⟨157, true, (122379/1000000)⟩, ⟨36, true, (37007/250000)⟩, ⟨358, true, (17633/100000)⟩, ⟨139, true, (8463/20000)⟩, ⟨135, true, (356127/500000)⟩, ⟨167, true, (184859/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 27, 28, 29, 30, 31, 33, 36, 37, 38, 42, 43, 44, 46, 48, 49, 51, 54, 55, 56, 59, 60, 65, 69, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [49, 63, 67, 36, 31, 28], ⟨79, true, (199261/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [27, 46, 66, 41, 43, 47, 48], ⟨378, true, (21259/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 65, 40, 13, 46, 48, 45], ⟨137, true, (402651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 66, 41, 14, 40, 50, 73], ⟨367, true, (112769/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [52, 67, 42, 15, 27, 68, 24], ⟨167, true, (46671/250000)⟩⟩, ⟨.polynomial 61, [70, 20], ⟨58, true, (381597/500000)⟩⟩, ⟨.polynomial 62, [80, 9], ⟨249, true, (28713/40000)⟩⟩, ⟨.polynomial 63, [3, 72], ⟨135, true, (712619/1000000)⟩⟩]
def state95 : List Endpoint := [⟨135, true, (712619/1000000)⟩, ⟨249, true, (28713/40000)⟩, ⟨58, true, (381597/500000)⟩, ⟨167, true, (46671/250000)⟩, ⟨367, true, (112769/1000000)⟩, ⟨137, true, (402651/1000000)⟩, ⟨378, true, (21259/125000)⟩, ⟨79, true, (199261/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 64, [10, 90, 85], ⟨24, true, (159699/500000)⟩⟩, ⟨.polynomial 0, [10, 90, 84], ⟨25, true, (453287/1000000)⟩⟩, ⟨.polynomial 131, [51, 40, 47], ⟨35, true, (178621/250000)⟩⟩, ⟨.polynomial 65, [52, 43, 7], ⟨37, true, (439807/1000000)⟩⟩, ⟨.polynomial 124, [51, 93, 24], ⟨45, true, (372553/1000000)⟩⟩, ⟨.polynomial 66, [95, 92, 29], ⟨48, true, (361673/1000000)⟩⟩, ⟨.polynomial 109, [53, 13, 81], ⟨49, true, (57741/125000)⟩⟩, ⟨.polynomial 67, [24, 96, 80], ⟨67, false, (56447/200000)⟩⟩]
def state96 : List Endpoint := [⟨67, false, (56447/200000)⟩, ⟨49, true, (57741/125000)⟩, ⟨48, true, (361673/1000000)⟩, ⟨45, true, (372553/1000000)⟩, ⟨37, true, (439807/1000000)⟩, ⟨35, true, (178621/250000)⟩, ⟨25, true, (453287/1000000)⟩, ⟨24, true, (159699/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 122, [48, 95, 31], ⟨78, true, (217677/500000)⟩⟩, ⟨.polynomial 70, [23, 93, 54], ⟨235, true, (214039/500000)⟩⟩, ⟨.polynomial 71, [24, 92, 14], ⟨237, true, (339401/1000000)⟩⟩, ⟨.polynomial 1, [96, 95, 37], ⟨245, true, (3707/10000)⟩⟩, ⟨.polynomial 72, [97, 94, 25], ⟨247, true, (324231/1000000)⟩⟩, ⟨.polynomial 73, [97, 56, 38], ⟨258, true, (544021/1000000)⟩⟩, ⟨.polynomial 125, [96, 57, 37], ⟨278, true, (402317/1000000)⟩⟩, ⟨.polynomial 75, [36, 56, 61], ⟨359, true, (219869/500000)⟩⟩]
def state97 : List Endpoint := [⟨359, true, (219869/500000)⟩, ⟨278, true, (402317/1000000)⟩, ⟨258, true, (544021/1000000)⟩, ⟨247, true, (324231/1000000)⟩, ⟨245, true, (3707/10000)⟩, ⟨237, true, (339401/1000000)⟩, ⟨235, true, (214039/500000)⟩, ⟨78, true, (217677/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 77, [95, 94, 44], ⟨139, true, (425341/1000000)⟩⟩, ⟨.polynomial 129, [37, 93, 65], ⟨145, true, (65053/200000)⟩⟩, ⟨.polynomial 80, [66, 91, 21], ⟨156, true, (402063/1000000)⟩⟩, ⟨.polynomial 6, [100, 73, 99, 19, 48], ⟨358, true, (35411/200000)⟩⟩, ⟨.polynomial 83, [62, 52, 21, 100, 81], ⟨248, true, (38751/200000)⟩⟩, ⟨.polynomial 84, [56, 53, 101, 54, 82], ⟨148, true, (29073/100000)⟩⟩, ⟨.polynomial 110, [19, 95, 111, 67, 39], ⟨357, true, (1137/6250)⟩⟩, ⟨.polynomial 130, [18, 96, 112, 49, 40], ⟨457, true, (2767/25000)⟩⟩]
def state98 : List Endpoint := [⟨457, true, (2767/25000)⟩, ⟨357, true, (1137/6250)⟩, ⟨148, true, (29073/100000)⟩, ⟨248, true, (38751/200000)⟩, ⟨358, true, (35411/200000)⟩, ⟨156, true, (402063/1000000)⟩, ⟨145, true, (65053/200000)⟩, ⟨139, true, (425341/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 85, [113, 49, 26, 97, 41], ⟨578, true, (53043/250000)⟩⟩, ⟨.polynomial 111, [63, 80, 112, 70, 62], ⟨36, true, (149997/1000000)⟩⟩, ⟨.polynomial 86, [64, 98, 113, 7, 63], ⟨16, true, (17473/100000)⟩⟩, ⟨.polynomial 118, [116, 32, 35, 4, 49], ⟨157, true, (24837/200000)⟩⟩, ⟨.polynomial 17, [24, 101, 117, 32, 20], ⟨357, true, (569/3125)⟩⟩, ⟨.polynomial 126, [37, 73, 20, 105, 47], ⟨47, true, (86407/500000)⟩⟩, ⟨.polynomial 127, [17, 101, 15, 105, 88], ⟨279, true, (59571/250000)⟩⟩, ⟨.polynomial 89, [36, 106, 72, 107, 58], ⟨179, true, (68331/500000)⟩⟩]
def state99 : List Endpoint := [⟨179, true, (68331/500000)⟩, ⟨279, true, (59571/250000)⟩, ⟨47, true, (86407/500000)⟩, ⟨357, true, (569/3125)⟩, ⟨157, true, (24837/200000)⟩, ⟨16, true, (17473/100000)⟩, ⟨36, true, (149997/1000000)⟩, ⟨578, true, (53043/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨179, true, (68331/500000)⟩, ⟨279, true, (59571/250000)⟩, ⟨47, true, (86407/500000)⟩, ⟨357, true, (569/3125)⟩, ⟨157, true, (24837/200000)⟩, ⟨16, true, (17473/100000)⟩, ⟨36, true, (149997/1000000)⟩, ⟨578, true, (53043/250000)⟩, ⟨457, true, (2767/25000)⟩, ⟨148, true, (29073/100000)⟩, ⟨248, true, (38751/200000)⟩, ⟨358, true, (35411/200000)⟩, ⟨156, true, (402063/1000000)⟩, ⟨145, true, (65053/200000)⟩, ⟨139, true, (425341/1000000)⟩, ⟨359, true, (219869/500000)⟩, ⟨258, true, (544021/1000000)⟩, ⟨245, true, (3707/10000)⟩, ⟨237, true, (339401/1000000)⟩, ⟨235, true, (214039/500000)⟩, ⟨49, true, (57741/125000)⟩, ⟨48, true, (361673/1000000)⟩, ⟨45, true, (372553/1000000)⟩, ⟨25, true, (453287/1000000)⟩, ⟨24, true, (159699/500000)⟩, ⟨135, true, (712619/1000000)⟩, ⟨249, true, (28713/40000)⟩, ⟨58, true, (381597/500000)⟩, ⟨167, true, (46671/250000)⟩, ⟨367, true, (112769/1000000)⟩, ⟨137, true, (402651/1000000)⟩, ⟨378, true, (21259/125000)⟩, ⟨469, true, (376353/1000000)⟩, ⟨236, true, (2088/15625)⟩, ⟨78, false, (562479/1000000)⟩, ⟨689, false, (91119/250000)⟩, ⟨56, false, (93647/200000)⟩, ⟨678, true, (10209/62500)⟩, ⟨468, true, (175673/1000000)⟩, ⟨568, true, (38131/125000)⟩, ⟨169, true, (239341/1000000)⟩, ⟨134, false, (337931/500000)⟩, ⟨28, true, (154721/1000000)⟩, ⟨489, true, (355111/1000000)⟩, ⟨149, true, (80427/250000)⟩, ⟨134, true, (487331/1000000)⟩, ⟨89, true, (156699/250000)⟩, ⟨56, true, (36501/100000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨289, false, (871201/1000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨48, false, (264456869/502000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 44, 46, 47, 48, 49, 55, 56, 57, 60, 61, 62, 64, 65, 67, 68, 70, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 112, [8, 65, 69, 7, 52], ⟨579, true, (21177/200000)⟩⟩, ⟨.polynomial 113, [43, 12, 28, 81, 60], ⟨38, true, (61249/500000)⟩⟩, ⟨.polynomial 90, [70, 8, 16, 49, 17, 7, 56], ⟨69, true, (298783/1000000)⟩⟩, ⟨.polynomial 91, [70, 1, 32, 30, 6, 84, 37], ⟨356, true, (25421/125000)⟩⟩, ⟨.polynomial 22, [69, 21, 47, 81, 73, 20, 62], ⟨478, true, (17/100)⟩⟩, ⟨.polynomial 94, [15, 77, 48, 38, 31, 54, 61], ⟨346, true, (171101/1000000)⟩⟩, ⟨.polynomial 96, [92, 18, 25, 11, 29, 79, 69], ⟨126, true, (187433/1000000)⟩⟩, ⟨.polynomial 29, [29, 73, 78, 12, 28, 19, 67], ⟨146, true, (113307/500000)⟩⟩]
def state100 : List Endpoint := [⟨146, true, (113307/500000)⟩, ⟨126, true, (187433/1000000)⟩, ⟨346, true, (171101/1000000)⟩, ⟨478, true, (17/100)⟩, ⟨356, true, (25421/125000)⟩, ⟨69, true, (298783/1000000)⟩, ⟨38, true, (61249/500000)⟩, ⟨579, true, (21177/200000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 31, [83, 36, 21, 37, 53, 75, 62], ⟨467, true, (349/2500)⟩⟩, ⟨.polynomial 97, [95, 48, 28, 90, 32, 58, 72], ⟨268, true, (146897/1000000)⟩⟩, ⟨.polynomial 115, [54, 91, 92, 48, 30, 76, 45], ⟨14, true, (122389/500000)⟩⟩, ⟨.polynomial 98, [20, 83, 59, 43, 85, 51, 52], ⟨689, true, (241357/1000000)⟩⟩, ⟨.polynomial 33, [57, 77, 60, 81, 86, 12, 65], ⟨379, true, (19421/125000)⟩⟩, ⟨.polynomial 34, [60, 78, 80, 59, 96, 1, 63], ⟨67, true, (180809/1000000)⟩⟩, ⟨.polynomial 132, [20, 61, 10], ⟨35, true, (5747/8000)⟩⟩, ⟨.polynomial 120, [78, 98, 18], ⟨37, false, (54839/100000)⟩⟩]
def state101 : List Endpoint := [⟨37, false, (54839/100000)⟩, ⟨35, true, (5747/8000)⟩, ⟨67, true, (180809/1000000)⟩, ⟨379, true, (19421/125000)⟩, ⟨689, true, (241357/1000000)⟩, ⟨14, true, (122389/500000)⟩, ⟨268, true, (146897/1000000)⟩, ⟨467, true, (349/2500)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 36, [22, 2, 45], ⟨37, true, (17743/40000)⟩⟩, ⟨.polynomial 123, [19, 100, 25], ⟨45, true, (188247/500000)⟩⟩, ⟨.polynomial 38, [101, 4, 85], ⟨56, true, (366809/1000000)⟩⟩, ⟨.polynomial 100, [0, 100, 58], ⟨58, true, (764857/1000000)⟩⟩, ⟨.polynomial 100, [1, 80, 101], ⟨568, false, (203237/500000)⟩⟩, ⟨.polynomial 40, [26, 102, 87], ⟨18, true, (36073/100000)⟩⟩, ⟨.polynomial 41, [8, 103, 59], ⟨78, true, (437153/1000000)⟩⟩, ⟨.polynomial 101, [104, 20, 11], ⟨89, true, (31657/50000)⟩⟩]
def state102 : List Endpoint := [⟨89, true, (31657/50000)⟩, ⟨78, true, (437153/1000000)⟩, ⟨18, true, (36073/100000)⟩, ⟨568, false, (203237/500000)⟩, ⟨58, true, (764857/1000000)⟩, ⟨56, true, (366809/1000000)⟩, ⟨45, true, (188247/500000)⟩, ⟨37, true, (17743/40000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 43, [103, 100, 15], ⟨247, true, (407/1250)⟩⟩, ⟨.polynomial 121, [19, 98, 17], ⟨134, true, (98143/200000)⟩⟩, ⟨.polynomial 50, [34, 96, 30], ⟨145, true, (65573/200000)⟩⟩, ⟨.polynomial 105, [97, 96, 27], ⟨149, true, (161331/500000)⟩⟩, ⟨.polynomial 51, [23, 97, 93], ⟨489, true, (89/250)⟩⟩, ⟨.polynomial 52, [33, 96, 57], ⟨156, true, (403869/1000000)⟩⟩, ⟨.polynomial 54, [54, 91], ⟨28, true, (3873/25000)⟩⟩, ⟨.polynomial 58, [4], ⟨134, false, (134427/200000)⟩⟩]
def state103 : List Endpoint := [⟨134, false, (134427/200000)⟩, ⟨28, true, (3873/25000)⟩, ⟨156, true, (403869/1000000)⟩, ⟨489, true, (89/250)⟩, ⟨149, true, (161331/500000)⟩, ⟨145, true, (65573/200000)⟩, ⟨134, true, (98143/200000)⟩, ⟨247, true, (407/1250)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨134, false, (134427/200000)⟩, ⟨28, true, (3873/25000)⟩, ⟨156, true, (403869/1000000)⟩, ⟨489, true, (89/250)⟩, ⟨149, true, (161331/500000)⟩, ⟨134, true, (98143/200000)⟩, ⟨247, true, (407/1250)⟩, ⟨89, true, (31657/50000)⟩, ⟨78, true, (437153/1000000)⟩, ⟨18, true, (36073/100000)⟩, ⟨568, false, (203237/500000)⟩, ⟨58, true, (764857/1000000)⟩, ⟨56, true, (366809/1000000)⟩, ⟨45, true, (188247/500000)⟩, ⟨37, true, (17743/40000)⟩, ⟨37, false, (54839/100000)⟩, ⟨35, true, (5747/8000)⟩, ⟨67, true, (180809/1000000)⟩, ⟨379, true, (19421/125000)⟩, ⟨14, true, (122389/500000)⟩, ⟨268, true, (146897/1000000)⟩, ⟨126, true, (187433/1000000)⟩, ⟨478, true, (17/100)⟩, ⟨356, true, (25421/125000)⟩, ⟨69, true, (298783/1000000)⟩, ⟨579, true, (21177/200000)⟩, ⟨179, true, (68331/500000)⟩, ⟨279, true, (59571/250000)⟩, ⟨47, true, (86407/500000)⟩, ⟨357, true, (569/3125)⟩, ⟨157, true, (24837/200000)⟩, ⟨36, true, (149997/1000000)⟩, ⟨578, true, (53043/250000)⟩, ⟨457, true, (2767/25000)⟩, ⟨358, true, (35411/200000)⟩, ⟨139, true, (425341/1000000)⟩, ⟨237, true, (339401/1000000)⟩, ⟨48, true, (361673/1000000)⟩, ⟨25, true, (453287/1000000)⟩, ⟨135, true, (712619/1000000)⟩, ⟨249, true, (28713/40000)⟩, ⟨367, true, (112769/1000000)⟩, ⟨137, true, (402651/1000000)⟩, ⟨378, true, (21259/125000)⟩, ⟨56, false, (93647/200000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨489, false, (12730423766551/25100000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨128, false, (786604641779/1000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨58, false, (866283/1000000)⟩, ⟨39, false, (770149410231/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨34, false, (32048502935993/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 43, 46, 50, 53, 55, 57, 58, 61, 62, 63, 68, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 59, [39], ⟨345, false, (287381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [59, 24, 13, 32, 59], ⟨36, false, (253293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 25, 14, 33, 78, 37, 65], ⟨169, true, (120519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [61, 32, 80, 17, 62, 2], ⟨347, false, (188613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [19, 45, 21, 35, 17, 73, 37], ⟨456, true, (46763/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [20, 46, 22, 36, 16, 39, 37], ⟨568, true, (307533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 72, 30, 37, 43, 74, 9], ⟨468, true, (88333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [64, 73, 31, 38, 15, 50, 67], ⟨678, true, (82229/500000)⟩⟩]
def state104 : List Endpoint := [⟨678, true, (82229/500000)⟩, ⟨468, true, (88333/500000)⟩, ⟨568, true, (307533/1000000)⟩, ⟨456, true, (46763/250000)⟩, ⟨347, false, (188613/500000)⟩, ⟨169, true, (120519/500000)⟩, ⟨36, false, (253293/1000000)⟩, ⟨345, false, (287381/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [52, 70, 25, 85, 66, 6], ⟨37, false, (546667/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [53, 71, 26, 86, 25, 32], ⟨357, true, (91537/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [54, 72, 27, 87, 23, 5], ⟨457, true, (11193/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [55, 73, 28, 88, 22, 5], ⟨578, true, (53249/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [68, 6, 87, 24, 68], ⟨56, false, (1863/4000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [69, 1, 21, 90, 69], ⟨78, false, (560287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 89, 31, 94, 50, 88], ⟨236, true, (133899/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [68, 76, 35, 36, 55, 19, 18], ⟨469, true, (15093/40000)⟩⟩]
def state105 : List Endpoint := [⟨469, true, (15093/40000)⟩, ⟨236, true, (133899/1000000)⟩, ⟨78, false, (560287/1000000)⟩, ⟨56, false, (1863/4000)⟩, ⟨578, true, (53249/250000)⟩, ⟨457, true, (11193/100000)⟩, ⟨357, true, (91537/500000)⟩, ⟨37, false, (546667/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [69, 77, 36, 37, 43, 42, 76], ⟨679, true, (11833/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 47, 59, 7, 97, 55, 96], ⟨27, true, (269169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [66, 78, 82, 40, 37, 27, 94], ⟨17, true, (84961/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 79, 44, 7, 58, 64, 54], ⟨137, true, (403857/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 80, 45, 8, 43, 66, 86], ⟨367, true, (113097/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [68, 81, 46, 9, 23, 82, 18], ⟨167, true, (47073/250000)⟩⟩, ⟨.polynomial 62, [92, 5], ⟨249, true, (35909/50000)⟩⟩, ⟨.polynomial 63, [2, 85], ⟨135, true, (712947/1000000)⟩⟩]
def state106 : List Endpoint := [⟨135, true, (712947/1000000)⟩, ⟨249, true, (35909/50000)⟩, ⟨167, true, (47073/250000)⟩, ⟨367, true, (113097/1000000)⟩, ⟨137, true, (403857/1000000)⟩, ⟨17, true, (84961/500000)⟩, ⟨27, true, (269169/1000000)⟩, ⟨679, true, (11833/100000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨135, true, (712947/1000000)⟩, ⟨249, true, (35909/50000)⟩, ⟨167, true, (47073/250000)⟩, ⟨367, true, (113097/1000000)⟩, ⟨137, true, (403857/1000000)⟩, ⟨17, true, (84961/500000)⟩, ⟨27, true, (269169/1000000)⟩, ⟨469, true, (15093/40000)⟩, ⟨236, true, (133899/1000000)⟩, ⟨78, false, (560287/1000000)⟩, ⟨56, false, (1863/4000)⟩, ⟨457, true, (11193/100000)⟩, ⟨357, true, (91537/500000)⟩, ⟨37, false, (546667/1000000)⟩, ⟨678, true, (82229/500000)⟩, ⟨468, true, (88333/500000)⟩, ⟨568, true, (307533/1000000)⟩, ⟨456, true, (46763/250000)⟩, ⟨347, false, (188613/500000)⟩, ⟨169, true, (120519/500000)⟩, ⟨134, false, (134427/200000)⟩, ⟨28, true, (3873/25000)⟩, ⟨489, true, (89/250)⟩, ⟨149, true, (161331/500000)⟩, ⟨134, true, (98143/200000)⟩, ⟨247, true, (407/1250)⟩, ⟨89, true, (31657/50000)⟩, ⟨568, false, (203237/500000)⟩, ⟨56, true, (366809/1000000)⟩, ⟨67, true, (180809/1000000)⟩, ⟨379, true, (19421/125000)⟩, ⟨268, true, (146897/1000000)⟩, ⟨356, true, (25421/125000)⟩, ⟨579, true, (21177/200000)⟩, ⟨47, true, (86407/500000)⟩, ⟨157, true, (24837/200000)⟩, ⟨36, true, (149997/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨478, false, (7117466987269/25100000000000)⟩, ⟨148, false, (278382740817173/502000000000000)⟩, ⟨135, false, (82347/100000)⟩, ⟨349, false, (175237390417807/251000000000000)⟩, ⟨259, false, (694671/1000000)⟩, ⟨258, false, (401520181927/500000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (17653/100000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 34, 36, 41, 42, 44, 47, 49, 52, 54, 55, 69, 70, 71, 73, 74, 75, 76, 78, 79, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 0, [6, 64, 58], ⟨25, true, (455169/1000000)⟩⟩, ⟨.polynomial 131, [37, 29, 33], ⟨35, true, (360087/500000)⟩⟩, ⟨.polynomial 65, [38, 31, 5], ⟨37, true, (443903/1000000)⟩⟩, ⟨.polynomial 124, [37, 67, 14], ⟨45, true, (23609/62500)⟩⟩, ⟨.polynomial 66, [69, 66, 19], ⟨48, true, (181333/500000)⟩⟩, ⟨.polynomial 67, [15, 69, 54], ⟨67, false, (1119/4000)⟩⟩, ⟨.polynomial 68, [34, 68, 22], ⟨58, true, (383671/500000)⟩⟩, ⟨.polynomial 71, [15, 64, 10], ⟨237, true, (84999/250000)⟩⟩]
def state107 : List Endpoint := [⟨237, true, (84999/250000)⟩, ⟨58, true, (383671/500000)⟩, ⟨67, false, (1119/4000)⟩, ⟨48, true, (181333/500000)⟩, ⟨45, true, (23609/62500)⟩, ⟨37, true, (443903/1000000)⟩, ⟨35, true, (360087/500000)⟩, ⟨25, true, (455169/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 1, [68, 67, 25], ⟨245, true, (93263/250000)⟩⟩, ⟨.polynomial 73, [68, 40, 25], ⟨258, true, (54743/100000)⟩⟩, ⟨.polynomial 125, [67, 41, 24], ⟨278, true, (80871/200000)⟩⟩, ⟨.polynomial 75, [23, 41, 44], ⟨359, true, (444327/1000000)⟩⟩, ⟨.polynomial 77, [66, 65, 31], ⟨139, true, (213519/500000)⟩⟩, ⟨.polynomial 80, [48, 62, 15], ⟨156, true, (405477/1000000)⟩⟩, ⟨.polynomial 6, [70, 51, 69, 14, 34], ⟨358, true, (89041/500000)⟩⟩, ⟨.polynomial 84, [39, 37, 70, 38, 58], ⟨148, true, (293203/1000000)⟩⟩]
def state108 : List Endpoint := [⟨148, true, (293203/1000000)⟩, ⟨358, true, (89041/500000)⟩, ⟨156, true, (405477/1000000)⟩, ⟨139, true, (213519/500000)⟩, ⟨359, true, (444327/1000000)⟩, ⟨278, true, (80871/200000)⟩, ⟨258, true, (54743/100000)⟩, ⟨245, true, (93263/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 110, [14, 65, 80, 48, 26], ⟨357, true, (18441/100000)⟩⟩, ⟨.polynomial 130, [13, 66, 81, 34, 27], ⟨457, true, (112777/1000000)⟩⟩, ⟨.polynomial 85, [82, 34, 11, 67, 28], ⟨578, true, (53657/250000)⟩⟩, ⟨.polynomial 111, [47, 57, 81, 51, 46], ⟨36, true, (2369/15625)⟩⟩, ⟨.polynomial 86, [48, 68, 82, 6, 47], ⟨16, true, (22087/125000)⟩⟩, ⟨.polynomial 118, [85, 25, 26, 4, 34], ⟨157, true, (5041/40000)⟩⟩, ⟨.polynomial 17, [19, 71, 86, 25, 16], ⟨357, true, (11573/62500)⟩⟩, ⟨.polynomial 127, [48, 70, 12, 74, 63], ⟨279, true, (239401/1000000)⟩⟩]
def state109 : List Endpoint := [⟨279, true, (239401/1000000)⟩, ⟨357, true, (11573/62500)⟩, ⟨157, true, (5041/40000)⟩, ⟨16, true, (22087/125000)⟩, ⟨36, true, (2369/15625)⟩, ⟨578, true, (53657/250000)⟩, ⟨457, true, (112777/1000000)⟩, ⟨357, true, (18441/100000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 89, [28, 75, 54, 76, 42], ⟨179, true, (137869/1000000)⟩⟩, ⟨.polynomial 112, [7, 72, 76, 6, 65], ⟨579, true, (53689/500000)⟩⟩, ⟨.polynomial 113, [47, 11, 19, 87, 71], ⟨38, true, (6161/50000)⟩⟩, ⟨.polynomial 90, [77, 7, 14, 55, 15, 6, 69], ⟨69, true, (60537/200000)⟩⟩, ⟨.polynomial 91, [77, 1, 31, 21, 5, 90, 37], ⟨356, true, (644/3125)⟩⟩, ⟨.polynomial 22, [76, 20, 51, 87, 80, 19, 73], ⟨478, true, (17089/100000)⟩⟩, ⟨.polynomial 98, [14, 83, 67, 37, 85, 49, 50], ⟨689, true, (24371/100000)⟩⟩, ⟨.polynomial 33, [55, 78, 68, 82, 86, 6, 72], ⟨379, true, (78069/500000)⟩⟩]
def state110 : List Endpoint := [⟨379, true, (78069/500000)⟩, ⟨689, true, (24371/100000)⟩, ⟨478, true, (17089/100000)⟩, ⟨356, true, (644/3125)⟩, ⟨69, true, (60537/200000)⟩, ⟨38, true, (6161/50000)⟩, ⟨579, true, (53689/500000)⟩, ⟨179, true, (137869/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨379, true, (78069/500000)⟩, ⟨689, true, (24371/100000)⟩, ⟨478, true, (17089/100000)⟩, ⟨356, true, (644/3125)⟩, ⟨69, true, (60537/200000)⟩, ⟨579, true, (53689/500000)⟩, ⟨179, true, (137869/1000000)⟩, ⟨279, true, (239401/1000000)⟩, ⟨357, true, (11573/62500)⟩, ⟨157, true, (5041/40000)⟩, ⟨16, true, (22087/125000)⟩, ⟨36, true, (2369/15625)⟩, ⟨578, true, (53657/250000)⟩, ⟨358, true, (89041/500000)⟩, ⟨139, true, (213519/500000)⟩, ⟨237, true, (84999/250000)⟩, ⟨48, true, (181333/500000)⟩, ⟨25, true, (455169/1000000)⟩, ⟨249, true, (35909/50000)⟩, ⟨167, true, (47073/250000)⟩, ⟨367, true, (113097/1000000)⟩, ⟨137, true, (403857/1000000)⟩, ⟨236, true, (133899/1000000)⟩, ⟨56, false, (1863/4000)⟩, ⟨568, true, (307533/1000000)⟩, ⟨89, true, (31657/50000)⟩, ⟨56, true, (366809/1000000)⟩, ⟨138, true, (6049/20000)⟩, ⟨368, true, (2329/20000)⟩, ⟨589, false, (634282263133/1000000000000)⟩, ⟨35, false, (82347/100000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19, 24, 27, 31, 33, 34, 35, 36, 40, 42, 48, 58, 60, 69, 70, 71, 78, 79, 80, 81, 83, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 98, 99] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 34, [26, 31, 33, 25, 44, 1, 29], ⟨67, true, (45587/250000)⟩⟩, ⟨.polynomial 132, [12, 27, 4], ⟨35, true, (144901/200000)⟩⟩, ⟨.polynomial 120, [32, 46, 10], ⟨37, false, (272651/500000)⟩⟩, ⟨.polynomial 38, [47, 2, 36], ⟨56, true, (92087/250000)⟩⟩, ⟨.polynomial 100, [0, 46, 28], ⟨58, true, (768881/1000000)⟩⟩, ⟨.polynomial 40, [15, 47, 37], ⟨18, true, (45337/125000)⟩⟩, ⟨.polynomial 101, [48, 10, 7], ⟨89, true, (127879/200000)⟩⟩, ⟨.polynomial 42, [29, 47, 10], ⟨235, true, (432979/1000000)⟩⟩]
def state111 : List Endpoint := [⟨235, true, (432979/1000000)⟩, ⟨89, true, (127879/200000)⟩, ⟨18, true, (45337/125000)⟩, ⟨58, true, (768881/1000000)⟩, ⟨56, true, (92087/250000)⟩, ⟨37, false, (272651/500000)⟩, ⟨35, true, (144901/200000)⟩, ⟨67, true, (45587/250000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 45, [47, 15, 13], ⟨259, true, (439779/1000000)⟩⟩, ⟨.polynomial 133, [17, 30, 18], ⟨135, true, (14301/20000)⟩⟩, ⟨.polynomial 47, [18, 10, 15], ⟨359, true, (112171/250000)⟩⟩, ⟨.polynomial 105, [46, 45, 17], ⟨149, true, (323869/1000000)⟩⟩, ⟨.polynomial 51, [14, 46, 43], ⟨489, true, (35689/100000)⟩⟩, ⟨.polynomial 52, [22, 46, 32], ⟨156, true, (407317/1000000)⟩⟩, ⟨.polynomial 53, [26, 19, 45], ⟨589, true, (207503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 35, 14, 26, 10, 28, 27], ⟨568, true, (38847/125000)⟩⟩]
def state112 : List Endpoint := [⟨568, true, (38847/125000)⟩, ⟨589, true, (207503/500000)⟩, ⟨156, true, (407317/1000000)⟩, ⟨489, true, (35689/100000)⟩, ⟨149, true, (323869/1000000)⟩, ⟨359, true, (112171/250000)⟩, ⟨135, true, (14301/20000)⟩, ⟨259, true, (439779/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [39, 49, 15, 60, 14, 19], ⟨357, true, (185817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [40, 50, 16, 61, 12, 1], ⟨578, true, (215583/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 49, 23, 0, 8, 45, 32], ⟨137, true, (405291/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 50, 24, 1, 22, 47, 55], ⟨367, true, (113549/1000000)⟩⟩]
def state113 : List Endpoint := [⟨367, true, (113549/1000000)⟩, ⟨137, true, (405291/1000000)⟩, ⟨578, true, (215583/1000000)⟩, ⟨357, true, (185817/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-181333/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-768881/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-127879/200000),[])]
def factor5 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-45337/125000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-432979/1000000),[])]
def factor9 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-35909/50000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-439779/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-112171/250000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-323869/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-407317/1000000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-405291/1000000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-113549/1000000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-644/3125),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-185817/1000000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-92087/250000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-60537/200000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-455169/1000000),[])]
def factor31 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-84999/250000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-144901/200000),[])]
def factor35 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-35689/100000),[])]
def factor36 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-207503/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (181333/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((181333/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (768881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((768881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (127879/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((127879/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (45337/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((45337/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (432979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((432979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (35909/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((35909/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (439779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((439779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (112171/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((112171/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (323869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((323869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (407317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((407317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (405291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((405291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (113549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((113549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (644/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((644/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (185817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((185817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (92087/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((92087/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (60537/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((60537/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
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
  · have he := hb (⟨25, true, (455169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((455169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (84999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((84999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨35, true, (144901/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((144901/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (35689/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((35689/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (207503/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((207503/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((38283/250000),(421053/1000000)), ((183827/1000000),(3087/8000)), ((326139/500000),(409567/500000)), ((501567/1000000),(331582803/502000000)), ((323951/500000),(409567/500000)), ((128957/250000),(31103/40000)), ((198247/500000),(153611/250000)), ((241553/1000000),(101427/250000)), ((498021/1000000),(317243/500000)), ((609651/1000000),(782919/1000000)), ((55793/62500),1), ((146333/1000000),(136869/500000)), ((37233/250000),(18377/50000)), ((170103/200000),1)]

def box0 : Box := [((33469/250000),(493071/1000000)), ((32207/250000),(6354/15625)), ((638537/1000000),(82347/100000)), ((489939/1000000),(331582803/502000000)), ((638537/1000000),(82347/100000)), ((232001/500000),(855767/1000000)), ((175133/500000),(127257/200000)), ((45339/200000),(15413/31250)), ((498021/1000000),(161281/250000)), ((559377/1000000),(795083/1000000)), ((35503/40000),1), ((133717/1000000),(286167/1000000)), ((128799/1000000),(424713/1000000)), ((203973/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(33469/250000)⟩, ⟨1,1,true,(32207/250000)⟩, ⟨2,3,true,(489939/1000000)⟩, ⟨2,11,false,(148929/500000)⟩, ⟨3,10,true,(35503/40000)⟩, ⟨3,11,false,(286167/1000000)⟩, ⟨4,0,false,(132027/250000)⟩, ⟨5,0,false,(493071/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((33469/250000),(493071/1000000)), ((32207/250000),(390491/1000000)), ((638537/1000000),(82341/100000)), ((489939/1000000),(331582803/502000000)), ((638537/1000000),(82347/100000)), ((124143/250000),(855767/1000000)), ((175133/500000),(127257/200000)), ((45339/200000),(15413/31250)), ((498021/1000000),(161281/250000)), ((559377/1000000),(795083/1000000)), ((35503/40000),1), ((133881/1000000),(286167/1000000)), ((32207/250000),(187393/500000)), ((824383/1000000),1)]
def cutGroup1 : List Cut := [⟨5,5,true,(124143/250000)⟩, ⟨6,12,true,(32207/250000)⟩, ⟨7,11,true,(133881/1000000)⟩, ⟨8,1,false,(390491/1000000)⟩, ⟨9,13,true,(824383/1000000)⟩, ⟨10,12,false,(383691/1000000)⟩, ⟨11,2,false,(82341/100000)⟩, ⟨12,12,false,(187393/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((33469/250000),(493071/1000000)), ((32207/250000),(390491/1000000)), ((638537/1000000),(82341/100000)), ((489939/1000000),(331582803/502000000)), ((638537/1000000),(82347/100000)), ((124143/250000),(157549/200000)), ((351061/1000000),(308679/500000)), ((45339/200000),(212903/500000)), ((498021/1000000),(637641/1000000)), ((37483/62500),(795083/1000000)), ((35503/40000),1), ((133881/1000000),(286167/1000000)), ((32207/250000),(187393/500000)), ((824383/1000000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(157549/200000)⟩, ⟨14,7,false,(457117/1000000)⟩, ⟨15,9,true,(37483/62500)⟩, ⟨16,6,true,(351061/1000000)⟩, ⟨17,6,false,(629763/1000000)⟩, ⟨18,6,false,(308679/500000)⟩, ⟨19,8,false,(637641/1000000)⟩, ⟨20,7,false,(212903/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((133893/1000000),(493071/1000000)), ((32207/250000),(390491/1000000)), ((323079/500000),(82341/100000)), ((489939/1000000),(331582803/502000000)), ((323079/500000),(82341/100000)), ((124143/250000),(157549/200000)), ((363303/1000000),(308679/500000)), ((226877/1000000),(212903/500000)), ((498021/1000000),(637093/1000000)), ((37483/62500),(392169/500000)), ((35503/40000),1), ((133881/1000000),(286167/1000000)), ((32207/250000),(187393/500000)), ((824383/1000000),1)]
def cutGroup3 : List Cut := [⟨21,7,true,(226877/1000000)⟩, ⟨22,9,false,(392169/500000)⟩, ⟨23,6,true,(363303/1000000)⟩, ⟨24,4,true,(323079/500000)⟩, ⟨24,8,false,(637093/1000000)⟩, ⟨25,2,true,(323079/500000)⟩, ⟨25,4,false,(82341/100000)⟩, ⟨26,0,true,(133893/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((149399/1000000),(493071/1000000)), ((145689/1000000),(390491/1000000)), ((323079/500000),(82341/100000)), ((496559/1000000),(331582803/502000000)), ((323079/500000),(82341/100000)), ((124143/250000),(157549/200000)), ((363303/1000000),(308679/500000)), ((226877/1000000),(212903/500000)), ((498021/1000000),(637093/1000000)), ((37483/62500),(392169/500000)), ((222229/250000),1), ((133893/1000000),(286167/1000000)), ((71117/500000),(187393/500000)), ((824383/1000000),1)]
def cutGroup4 : List Cut := [⟨27,11,true,(133893/1000000)⟩, ⟨28,12,true,(71117/500000)⟩, ⟨29,1,true,(71117/500000)⟩, ⟨0,0,true,(8533/62500)⟩, ⟨30,0,true,(149399/1000000)⟩, ⟨1,1,true,(145689/1000000)⟩, ⟨2,3,true,(496559/1000000)⟩, ⟨3,10,true,(222229/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((149399/1000000),(425049/1000000)), ((145689/1000000),(390431/1000000)), ((323079/500000),(411141/500000)), ((496559/1000000),(331582803/502000000)), ((323079/500000),(82341/100000)), ((102419/200000),(157549/200000)), ((363303/1000000),(308679/500000)), ((226877/1000000),(212903/500000)), ((498021/1000000),(637093/1000000)), ((37483/62500),(392169/500000)), ((222229/250000),1), ((17153/125000),(27587/100000)), ((145689/1000000),(187393/500000)), ((420327/500000),1)]
def cutGroup5 : List Cut := [⟨3,11,false,(27587/100000)⟩, ⟨5,0,false,(425049/1000000)⟩, ⟨5,5,true,(102419/200000)⟩, ⟨6,12,true,(145689/1000000)⟩, ⟨7,11,true,(17153/125000)⟩, ⟨8,1,false,(390431/1000000)⟩, ⟨9,13,true,(420327/500000)⟩, ⟨11,2,false,(411141/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((149399/1000000),(425049/1000000)), ((145689/1000000),(388801/1000000)), ((323079/500000),(411141/500000)), ((496559/1000000),(331582803/502000000)), ((323079/500000),(82341/100000)), ((102419/200000),(783749/1000000)), ((14647/40000),(616683/1000000)), ((23489/100000),(102077/250000)), ((498021/1000000),(637093/1000000)), ((76027/125000),(392169/500000)), ((222229/250000),1), ((17153/125000),(27587/100000)), ((145689/1000000),(187363/500000)), ((420327/500000),1)]
def cutGroup6 : List Cut := [⟨12,12,false,(187363/500000)⟩, ⟨13,5,false,(783749/1000000)⟩, ⟨31,1,false,(388801/1000000)⟩, ⟨15,9,true,(76027/125000)⟩, ⟨16,6,true,(14647/40000)⟩, ⟨18,6,false,(616683/1000000)⟩, ⟨20,7,false,(102077/250000)⟩, ⟨21,7,true,(23489/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((149399/1000000),(425049/1000000)), ((145689/1000000),(388801/1000000)), ((646627/1000000),(205551/250000)), ((496559/1000000),(331582803/502000000)), ((646627/1000000),(411141/500000)), ((102419/200000),(783749/1000000)), ((370491/1000000),(616683/1000000)), ((23489/100000),(102077/250000)), ((498021/1000000),(636677/1000000)), ((76027/125000),(392163/500000)), ((222229/250000),1), ((137453/1000000),(27587/100000)), ((145689/1000000),(187363/500000)), ((420327/500000),1)]
def cutGroup7 : List Cut := [⟨22,9,false,(392163/500000)⟩, ⟨23,6,true,(370491/1000000)⟩, ⟨24,4,true,(646627/1000000)⟩, ⟨24,8,false,(636677/1000000)⟩, ⟨25,2,true,(646627/1000000)⟩, ⟨25,4,false,(411141/500000)⟩, ⟨27,11,true,(137453/1000000)⟩, ⟨32,2,false,(205551/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((38283/250000),(425049/1000000)), ((183827/1000000),(388801/1000000)), ((326139/500000),(205551/250000)), ((500119/1000000),(331582803/502000000)), ((646627/1000000),(205551/250000)), ((102419/200000),(783749/1000000)), ((370491/1000000),(616683/1000000)), ((23489/100000),(102077/250000)), ((498021/1000000),(636677/1000000)), ((76027/125000),(392163/500000)), ((55793/62500),1), ((137453/1000000),(27587/100000)), ((73303/500000),(187363/500000)), ((420327/500000),1)]
def cutGroup8 : List Cut := [⟨33,4,false,(205551/250000)⟩, ⟨28,12,true,(73303/500000)⟩, ⟨29,1,true,(73303/500000)⟩, ⟨30,0,true,(38283/250000)⟩, ⟨30,1,true,(183827/1000000)⟩, ⟨34,2,true,(326139/500000)⟩, ⟨2,3,true,(500119/1000000)⟩, ⟨3,10,true,(55793/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((38283/250000),(421053/1000000)), ((183827/1000000),(388801/1000000)), ((326139/500000),(819363/1000000)), ((500119/1000000),(331582803/502000000)), ((646627/1000000),(205551/250000)), ((128957/250000),(783749/1000000)), ((370491/1000000),(616683/1000000)), ((23489/100000),(102077/250000)), ((498021/1000000),(636677/1000000)), ((76027/125000),(392163/500000)), ((55793/62500),1), ((145681/1000000),(136869/500000)), ((73737/500000),(4669/12500)), ((170103/200000),1)]
def cutGroup9 : List Cut := [⟨3,11,false,(136869/500000)⟩, ⟨5,0,false,(421053/1000000)⟩, ⟨5,5,true,(128957/250000)⟩, ⟨6,12,true,(73737/500000)⟩, ⟨7,11,true,(145681/1000000)⟩, ⟨9,13,true,(170103/200000)⟩, ⟨11,2,false,(819363/1000000)⟩, ⟨12,12,false,(4669/12500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((38283/250000),(421053/1000000)), ((183827/1000000),(3087/8000)), ((326139/500000),(819363/1000000)), ((501567/1000000),(331582803/502000000)), ((646627/1000000),(205551/250000)), ((128957/250000),(31103/40000)), ((198247/500000),(153611/250000)), ((23489/100000),(102077/250000)), ((498021/1000000),(25431/40000)), ((609651/1000000),(392163/500000)), ((55793/62500),1), ((145681/1000000),(136869/500000)), ((73737/500000),(18377/50000)), ((170103/200000),1)]
def cutGroup10 : List Cut := [⟨35,3,true,(501567/1000000)⟩, ⟨36,12,false,(18377/50000)⟩, ⟨13,5,false,(31103/40000)⟩, ⟨31,1,false,(3087/8000)⟩, ⟨15,9,true,(609651/1000000)⟩, ⟨16,6,true,(198247/500000)⟩, ⟨18,6,false,(153611/250000)⟩, ⟨19,8,false,(25431/40000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((38283/250000),(421053/1000000)), ((183827/1000000),(3087/8000)), ((326139/500000),(409567/500000)), ((501567/1000000),(331582803/502000000)), ((323951/500000),(819363/1000000)), ((128957/250000),(31103/40000)), ((198247/500000),(153611/250000)), ((241553/1000000),(101427/250000)), ((498021/1000000),(317243/500000)), ((609651/1000000),(782919/1000000)), ((55793/62500),1), ((146333/1000000),(136869/500000)), ((73737/500000),(18377/50000)), ((170103/200000),1)]
def cutGroup11 : List Cut := [⟨20,7,false,(101427/250000)⟩, ⟨21,7,true,(241553/1000000)⟩, ⟨22,9,false,(782919/1000000)⟩, ⟨24,4,true,(323951/500000)⟩, ⟨24,8,false,(317243/500000)⟩, ⟨25,4,false,(819363/1000000)⟩, ⟨27,11,true,(146333/1000000)⟩, ⟨32,2,false,(409567/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨33,4,false,(409567/500000)⟩, ⟨28,12,true,(37233/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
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
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  exact coordinate_bounds p hbox hs hstate113


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-9955217591/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-332711562357/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-9200985501129/251000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-21570558471/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-241725135039/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-40440432531/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-100354729765569/502000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-98686841407/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-274140377009/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-53351264787/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48184954869/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((22899133153/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-48791494557/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42443408877/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-31440960329/500000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-82997406577/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-755675977/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((62111626663/100000000000))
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
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((635307/1000000))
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

def seeds : List Endpoint := [⟨589, false, (74895760593/125000000000)⟩, ⟨578, false, (68944886721/200000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨145, false, (247926834987/500000000000)⟩, ⟨139, false, (73273646271/125000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨137, false, (273034481801/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨358, false, (21807492343/62500000000)⟩, ⟨357, false, (321113/1000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨134, false, (176007447259267/251000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨129, false, (18820864681/50000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨247, false, (481408006989/1000000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨239, false, (635307/1000000)⟩, ⟨235, false, (635307/1000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨49, false, (39748743929/50000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨45, false, (62111626663/100000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨38, false, (32496266643/100000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨29, false, (19153366239/50000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨24, false, (2062050074139/4016000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (262496564187/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (44420639461837/251000000000000)⟩, ⟨145, true, (74863986195497/251000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (140181/500000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (101439240591/500000000000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨289, true, (1734940297/4000000000)⟩, ⟨279, true, (4262392251/40000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨258, true, (194106773929/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (101328872859/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (96079928977301/251000000000000)⟩, ⟨38, true, (524519227/4000000000)⟩, ⟨37, true, (332711562357/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (14165497647/100000000000)⟩, ⟨27, true, (32036693997/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (74895760593/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((74895760593/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (68944886721/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((68944886721/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (78683791733/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((78683791733/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (11898428886939/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((11898428886939/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (136166166493543/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((136166166493543/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (16526829606329/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((16526829606329/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (247926834987/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((247926834987/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (73273646271/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((73273646271/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (224466604657/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((224466604657/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (273034481801/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((273034481801/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (335101/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((335101/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (21807492343/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((21807492343/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (321113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((321113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (409567/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((409567/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (170728660779419/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((170728660779419/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (187812525022407/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((187812525022407/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (176007447259267/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((176007447259267/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (82572508751/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((82572508751/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (18820864681/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((18820864681/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (684956155801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((684956155801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (335101/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((335101/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (29930540521/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((29930540521/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (481408006989/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((481408006989/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (379541003605531/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((379541003605531/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (23336331779/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((23336331779/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (635307/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((635307/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (635307/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((635307/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (42468345223/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((42468345223/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (426218646033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((426218646033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (39748743929/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((39748743929/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (258123637/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((258123637/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (62111626663/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((62111626663/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (93747563449/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((93747563449/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (32496266643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((32496266643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (409567/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((409567/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (154920071022699/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((154920071022699/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (19153366239/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((19153366239/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (568300001727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((568300001727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2062050074139/4016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2062050074139/4016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (262496564187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-262496564187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (44420639461837/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-44420639461837/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (74863986195497/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-74863986195497/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (140181/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-140181/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (101439240591/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-101439240591/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (252073165013/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-252073165013/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (90433/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-90433/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (1734940297/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-1734940297/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,7,9) true (4262392251/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
              [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4262392251/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (274140377009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-274140377009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (194106773929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-194106773929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4082600293/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4082600293/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (101328872859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-101328872859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (96079928977301/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-96079928977301/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (524519227/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-524519227/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (332711562357/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-332711562357/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,9) true (14165497647/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-14165497647/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (32036693997/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-32036693997/200000000000))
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(-1,[457, 789]), (1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,4,1,7,8⟩
def clause : Clause := [[(-1,[149, 789]), (-1,[479, 189]), (1,[489, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,2,3,4,8⟩
def clause : Clause := [[(-1,[239, 489]), (-1,[249, 389]), (1,[289, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 6 3 4 7 9
def clause : Clause := [[(1,[347, 269]), (-1,[479, 236]), (-1,[379, 246]), (-1,[349, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 4 7 8 9
def clause : Clause := [[(1,[478, 269]), (-1,[789, 246]), (-1,[489, 267]), (-1,[479, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (-1,[567, 18]), (1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 0 4 5 1
def clause : Clause := [[(-1,[45, 168]), (-1,[145, 68]), (-1,[15, 468]), (1,[14, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C126

namespace C127
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 1 6 0 2 3 7
def clause : Clause := [[(-1,[23, 167]), (-1,[237, 16]), (1,[37, 126]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C138

namespace C139
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 3 9 5 6 7 8
def clause : Clause := [[(-1,[567, 389]), (1,[678, 359]), (-1,[578, 369]), (-1,[568, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(1,[35]), (1,[59]), (-1,[39]), (-1,[359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.1
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    signed_clause hs C138.terms (by
      have h := p.upper_area.2
      norm_num [C138.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [98, 90, 75], ⟨25, true, (346183/1000000)⟩⟩, ⟨.polynomial 1, [79, 77, 54], ⟨245, true, (181487/500000)⟩⟩, ⟨.polynomial 2, [77, 75, 49], ⟨125, true, (23007/50000)⟩⟩, ⟨.polynomial 3, [78, 73, 45], ⟨259, true, (292559/1000000)⟩⟩, ⟨.polynomial 4, [70, 59, 53], ⟨349, true, (194439/500000)⟩⟩, ⟨.polynomial 5, [4, 91, 104, 93, 41], ⟨15, true, (106623/1000000)⟩⟩, ⟨.polynomial 6, [102, 91, 100, 97, 34], ⟨36, true, (118633/1000000)⟩⟩, ⟨.polynomial 7, [107, 83, 6, 85, 31], ⟨26, true, (99659/1000000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (99659/1000000)⟩, ⟨36, true, (118633/1000000)⟩, ⟨15, true, (106623/1000000)⟩, ⟨349, true, (194439/500000)⟩, ⟨259, true, (292559/1000000)⟩, ⟨125, true, (23007/50000)⟩, ⟨245, true, (181487/500000)⟩, ⟨25, true, (346183/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 68, 73, 72, 24], ⟨358, true, (164003/1000000)⟩⟩, ⟨.polynomial 9, [74, 68, 4, 69, 25], ⟨389, true, (191727/1000000)⟩⟩, ⟨.polynomial 10, [74, 66, 73, 72, 17], ⟨356, true, (19323/125000)⟩⟩, ⟨.polynomial 11, [78, 59, 76, 61, 25], ⟨148, true, (48987/200000)⟩⟩, ⟨.polynomial 12, [108, 87, 102, 95, 49], ⟨357, true, (159227/1000000)⟩⟩, ⟨.polynomial 13, [106, 88, 103, 11, 50], ⟨457, true, (122041/1000000)⟩⟩, ⟨.polynomial 14, [104, 88, 103, 89, 51], ⟨578, true, (177099/1000000)⟩⟩, ⟨.polynomial 15, [9, 2, 105, 79, 49], ⟨157, true, (49759/500000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (49759/500000)⟩, ⟨578, true, (177099/1000000)⟩, ⟨457, true, (122041/1000000)⟩, ⟨357, true, (159227/1000000)⟩, ⟨148, true, (48987/200000)⟩, ⟨356, true, (19323/125000)⟩, ⟨389, true, (191727/1000000)⟩, ⟨358, true, (164003/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 57, 105, 61, 18], ⟨59, true, (119833/1000000)⟩⟩, ⟨.polynomial 17, [116, 67, 103, 96, 35], ⟨14, true, (39003/200000)⟩⟩, ⟨.polynomial 18, [117, 63, 104, 15, 36], ⟨15, true, (68331/500000)⟩⟩, ⟨.polynomial 19, [79, 64, 78, 65, 32], ⟨189, true, (21049/100000)⟩⟩, ⟨.polynomial 20, [115, 64, 110, 78, 32], ⟨67, true, (123293/1000000)⟩⟩, ⟨.polynomial 21, [7, 60, 70, 6, 25], ⟨579, true, (102563/1000000)⟩⟩, ⟨.polynomial 22, [119, 72, 108, 99, 51], ⟨129, true, (130901/1000000)⟩⟩, ⟨.polynomial 23, [100, 62, 92, 72, 26], ⟨279, true, (44249/200000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (44249/200000)⟩, ⟨129, true, (130901/1000000)⟩, ⟨579, true, (102563/1000000)⟩, ⟨67, true, (123293/1000000)⟩, ⟨189, true, (21049/100000)⟩, ⟨15, true, (68331/500000)⟩, ⟨14, true, (39003/200000)⟩, ⟨59, true, (119833/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 63, 73, 4, 27], ⟨179, true, (9603/100000)⟩⟩, ⟨.polynomial 25, [82, 8, 15, 116, 81, 114, 59], ⟨689, true, (157701/1000000)⟩⟩, ⟨.polynomial 26, [66, 25, 111, 23, 113, 102, 47], ⟨16, true, (33723/250000)⟩⟩, ⟨.polynomial 27, [89, 102, 85, 24, 88, 103, 53], ⟨167, true, (121813/1000000)⟩⟩, ⟨.polynomial 28, [90, 24, 84, 25, 87, 104, 54], ⟨169, true, (75513/500000)⟩⟩, ⟨.polynomial 29, [68, 27, 77, 104, 78, 103, 49], ⟨478, true, (142953/1000000)⟩⟩, ⟨.polynomial 30, [29, 81, 105, 12, 120, 109, 36], ⟨27, true, (98609/500000)⟩⟩, ⟨.polynomial 31, [93, 79, 2, 96, 87, 19, 38], ⟨468, true, (107083/1000000)⟩⟩]
def state3 : List Endpoint := [⟨468, true, (107083/1000000)⟩, ⟨27, true, (98609/500000)⟩, ⟨478, true, (142953/1000000)⟩, ⟨169, true, (75513/500000)⟩, ⟨167, true, (121813/1000000)⟩, ⟨16, true, (33723/250000)⟩, ⟨689, true, (157701/1000000)⟩, ⟨179, true, (9603/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨468, true, (107083/1000000)⟩, ⟨27, true, (98609/500000)⟩, ⟨478, true, (142953/1000000)⟩, ⟨169, true, (75513/500000)⟩, ⟨167, true, (121813/1000000)⟩, ⟨16, true, (33723/250000)⟩, ⟨689, true, (157701/1000000)⟩, ⟨179, true, (9603/100000)⟩, ⟨279, true, (44249/200000)⟩, ⟨129, true, (130901/1000000)⟩, ⟨579, true, (102563/1000000)⟩, ⟨67, true, (123293/1000000)⟩, ⟨15, true, (68331/500000)⟩, ⟨14, true, (39003/200000)⟩, ⟨157, true, (49759/500000)⟩, ⟨578, true, (177099/1000000)⟩, ⟨457, true, (122041/1000000)⟩, ⟨357, true, (159227/1000000)⟩, ⟨356, true, (19323/125000)⟩, ⟨358, true, (164003/1000000)⟩, ⟨26, true, (99659/1000000)⟩, ⟨36, true, (118633/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨578, false, (68944886721/200000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨145, false, (247926834987/500000000000)⟩, ⟨139, false, (73273646271/125000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨137, false, (273034481801/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨358, false, (21807492343/62500000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨247, false, (481408006989/1000000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨239, false, (635307/1000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨49, false, (39748743929/50000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨45, false, (62111626663/100000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨38, false, (32496266643/100000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨24, false, (2062050074139/4016000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (262496564187/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (74863986195497/251000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (101439240591/500000000000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (101328872859/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (96079928977301/251000000000000)⟩, ⟨38, true, (524519227/4000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 75, 76, 77, 78, 81, 83, 84, 86, 88, 90, 92, 94, 96, 97, 98, 99, 100, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 121, 122, 123, 124, 125, 126, 128, 131, 133] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 10, 6, 90, 86, 59, 23], ⟨69, true, (4489/25000)⟩⟩, ⟨.polynomial 33, [20, 12, 90, 68, 95, 60, 53], ⟨678, true, (23673/200000)⟩⟩, ⟨.polynomial 34, [76, 6, 67, 69, 75, 61, 36], ⟨467, true, (117997/1000000)⟩⟩, ⟨.polynomial 35, [64, 69, 71, 61, 22, 6, 37], ⟨689, true, (18487/100000)⟩⟩, ⟨.polynomial 36, [77, 60, 72, 66, 75, 11, 31], ⟨379, true, (155221/1000000)⟩⟩, ⟨.polynomial 37, [96, 61, 64, 91, 95, 1, 27], ⟨67, true, (134911/1000000)⟩⟩, ⟨.polynomial 38, [26, 98, 87], ⟨24, true, (285659/1000000)⟩⟩, ⟨.polynomial 39, [8, 97, 85], ⟨25, true, (191609/500000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (191609/500000)⟩, ⟨24, true, (285659/1000000)⟩, ⟨67, true, (134911/1000000)⟩, ⟨379, true, (155221/1000000)⟩, ⟨689, true, (18487/100000)⟩, ⟨467, true, (117997/1000000)⟩, ⟨678, true, (23673/200000)⟩, ⟨69, true, (4489/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [29, 2, 75], ⟨37, true, (21659/62500)⟩⟩, ⟨.polynomial 41, [30, 8, 75], ⟨39, true, (391193/1000000)⟩⟩, ⟨.polynomial 42, [102, 97, 10], ⟨48, true, (293083/1000000)⟩⟩, ⟨.polynomial 43, [101, 5, 70], ⟨56, true, (320911/1000000)⟩⟩, ⟨.polynomial 44, [17, 99, 69], ⟨18, true, (80223/250000)⟩⟩, ⟨.polynomial 45, [7, 100, 11], ⟨78, true, (86569/250000)⟩⟩, ⟨.polynomial 46, [99, 93, 32], ⟨235, true, (42573/125000)⟩⟩, ⟨.polynomial 47, [96, 91, 12], ⟨247, true, (303997/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (303997/1000000)⟩, ⟨235, true, (42573/125000)⟩, ⟨78, true, (86569/250000)⟩, ⟨18, true, (80223/250000)⟩, ⟨56, true, (320911/1000000)⟩, ⟨48, true, (293083/1000000)⟩, ⟨39, true, (391193/1000000)⟩, ⟨37, true, (21659/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [94, 93, 30], ⟨125, true, (233329/500000)⟩⟩, ⟨.polynomial 49, [95, 25, 27], ⟨259, true, (52101/125000)⟩⟩, ⟨.polynomial 50, [90, 13, 80], ⟨349, true, (451099/1000000)⟩⟩, ⟨.polynomial 51, [36, 14, 29], ⟨359, true, (417011/1000000)⟩⟩, ⟨.polynomial 52, [89, 87, 24], ⟨137, true, (307813/1000000)⟩⟩, ⟨.polynomial 53, [90, 87, 24], ⟨139, true, (168513/500000)⟩⟩, ⟨.polynomial 54, [38, 85, 36], ⟨145, true, (314559/1000000)⟩⟩, ⟨.polynomial 55, [86, 85, 30], ⟨149, true, (28203/100000)⟩⟩]
def state6 : List Endpoint := [⟨149, true, (28203/100000)⟩, ⟨145, true, (314559/1000000)⟩, ⟨139, true, (168513/500000)⟩, ⟨137, true, (307813/1000000)⟩, ⟨359, true, (417011/1000000)⟩, ⟨349, true, (451099/1000000)⟩, ⟨259, true, (52101/125000)⟩, ⟨125, true, (233329/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [26, 86, 80], ⟨489, true, (328953/1000000)⟩⟩, ⟨.polynomial 57, [39, 84, 29], ⟨156, true, (314331/1000000)⟩⟩, ⟨.polynomial 58, [41, 36, 82], ⟨589, true, (186331/500000)⟩⟩, ⟨.polynomial 59, [20, 75], ⟨28, true, (71039/500000)⟩⟩, ⟨.polynomial 60, [15, 58], ⟨13, true, (180071/1000000)⟩⟩, ⟨.polynomial 61, [13, 84], ⟨47, true, (18927/125000)⟩⟩, ⟨.polynomial 62, [12, 84], ⟨59, true, (185261/1000000)⟩⟩, ⟨.polynomial 63, [115, 72], ⟨234, true, (73853/500000)⟩⟩]
def state7 : List Endpoint := [⟨234, true, (73853/500000)⟩, ⟨59, true, (185261/1000000)⟩, ⟨47, true, (18927/125000)⟩, ⟨13, true, (180071/1000000)⟩, ⟨28, true, (71039/500000)⟩, ⟨589, true, (186331/500000)⟩, ⟨156, true, (314331/1000000)⟩, ⟨489, true, (328953/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [100, 63], ⟨378, true, (16259/125000)⟩⟩, ⟨.polynomial 65, [7, 61], ⟨146, true, (161973/1000000)⟩⟩, ⟨.polynomial 66, [2], ⟨123, true, (73853/500000)⟩⟩, ⟨.polynomial 67, [12], ⟨134, false, (685441/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [91, 117, 128, 56, 90, 85], ⟨56, false, (499051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [91, 115, 127, 38, 134, 89], ⟨37, false, (535819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [92, 116, 128, 39, 10, 84], ⟨78, false, (550191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [93, 117, 129, 40, 94, 82], ⟨247, false, (476489/1000000)⟩⟩]
def state8 : List Endpoint := [⟨247, false, (476489/1000000)⟩, ⟨78, false, (550191/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨56, false, (499051/1000000)⟩, ⟨134, false, (685441/1000000)⟩, ⟨123, true, (73853/500000)⟩, ⟨146, true, (161973/1000000)⟩, ⟨378, true, (16259/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 118, 130, 41, 135, 25], ⟨357, true, (33861/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [95, 119, 131, 42, 12, 6, 75], ⟨137, false, (497399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [94, 60, 30, 63, 32, 11], ⟨69, true, (22511/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 61, 31, 64, 131, 21, 103], ⟨169, true, (188601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [96, 3, 134, 35, 95, 77], ⟨378, false, (152177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [97, 4, 135, 36, 57, 115], ⟨157, true, (107039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [8, 113, 40, 67, 141, 5], ⟨356, true, (157939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [9, 114, 41, 68, 140, 121, 63], ⟨456, true, (182109/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (182109/1000000)⟩, ⟨356, true, (157939/1000000)⟩, ⟨157, true, (107039/1000000)⟩, ⟨378, false, (152177/500000)⟩, ⟨169, true, (188601/1000000)⟩, ⟨69, true, (22511/125000)⟩, ⟨137, false, (497399/1000000)⟩, ⟨357, true, (33861/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨456, true, (182109/1000000)⟩, ⟨356, true, (157939/1000000)⟩, ⟨157, true, (107039/1000000)⟩, ⟨378, false, (152177/500000)⟩, ⟨169, true, (188601/1000000)⟩, ⟨69, true, (22511/125000)⟩, ⟨137, false, (497399/1000000)⟩, ⟨357, true, (33861/200000)⟩, ⟨247, false, (476489/1000000)⟩, ⟨78, false, (550191/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨56, false, (499051/1000000)⟩, ⟨134, false, (685441/1000000)⟩, ⟨146, true, (161973/1000000)⟩, ⟨378, true, (16259/125000)⟩, ⟨59, true, (185261/1000000)⟩, ⟨47, true, (18927/125000)⟩, ⟨589, true, (186331/500000)⟩, ⟨156, true, (314331/1000000)⟩, ⟨489, true, (328953/1000000)⟩, ⟨149, true, (28203/100000)⟩, ⟨139, true, (168513/500000)⟩, ⟨137, true, (307813/1000000)⟩, ⟨359, true, (417011/1000000)⟩, ⟨349, true, (451099/1000000)⟩, ⟨125, true, (233329/500000)⟩, ⟨78, true, (86569/250000)⟩, ⟨18, true, (80223/250000)⟩, ⟨56, true, (320911/1000000)⟩, ⟨48, true, (293083/1000000)⟩, ⟨25, true, (191609/500000)⟩, ⟨67, true, (134911/1000000)⟩, ⟨379, true, (155221/1000000)⟩, ⟨689, true, (18487/100000)⟩, ⟨467, true, (117997/1000000)⟩, ⟨279, true, (44249/200000)⟩, ⟨129, true, (130901/1000000)⟩, ⟨579, true, (102563/1000000)⟩, ⟨14, true, (39003/200000)⟩, ⟨457, true, (122041/1000000)⟩, ⟨358, true, (164003/1000000)⟩, ⟨36, true, (118633/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨145, false, (247926834987/500000000000)⟩, ⟨139, false, (73273646271/125000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨239, false, (635307/1000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨49, false, (39748743929/50000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨45, false, (62111626663/100000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (96079928977301/251000000000000)⟩, ⟨38, true, (524519227/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 31, 34, 35, 36, 37, 40, 42, 43, 44, 45, 56, 57, 58, 61, 64, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 107, 108, 110, 111, 112, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [66, 77, 5, 41, 29, 81, 19], ⟨468, true, (77567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [67, 78, 6, 42, 97, 41, 18], ⟨568, true, (26273/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 79, 7, 43, 28, 16, 72], ⟨678, true, (33327/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 42, 100, 19, 98, 23, 76], ⟨179, true, (121303/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [15, 76, 35, 101, 100, 2], ⟨578, true, (17829/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 2, 99, 36, 107, 98, 97], ⟨236, true, (124439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [65, 6, 94, 96, 97, 31], ⟨126, true, (77869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 20, 0, 97, 99, 88, 85], ⟨368, true, (115879/1000000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (115879/1000000)⟩, ⟨126, true, (77869/500000)⟩, ⟨236, true, (124439/1000000)⟩, ⟨578, true, (17829/100000)⟩, ⟨179, true, (121303/1000000)⟩, ⟨678, true, (33327/250000)⟩, ⟨568, true, (26273/100000)⟩, ⟨468, true, (77567/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [16, 42, 93, 98, 97, 43], ⟨269, true, (35727/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [64, 80, 93, 2, 98, 29, 28], ⟨469, true, (174317/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [65, 81, 94, 3, 45, 6, 80], ⟨679, true, (22851/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 44, 2, 95, 112, 38, 106], ⟨16, true, (142301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [63, 30, 91, 13, 114, 42, 113], ⟨26, true, (125949/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 15, 35, 20, 115, 43, 114], ⟨27, true, (202057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [64, 51, 46, 21, 95, 90, 33], ⟨478, true, (30521/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [63, 19, 92, 94, 97, 39], ⟨346, true, (151551/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (151551/1000000)⟩, ⟨478, true, (30521/200000)⟩, ⟨27, true, (202057/1000000)⟩, ⟨26, true, (125949/1000000)⟩, ⟨16, true, (142301/1000000)⟩, ⟨679, true, (22851/200000)⟩, ⟨469, true, (174317/500000)⟩, ⟨269, true, (35727/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 20, 93, 95, 96, 39], ⟨356, true, (176263/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [65, 21, 94, 96, 68, 90], ⟨156, false, (272233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 20, 93, 57, 116, 46, 6], ⟨67, true, (3697/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [66, 21, 94, 58, 18, 17, 90], ⟨678, true, (69123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [64, 90, 94, 5, 58, 47, 115], ⟨17, true, (78861/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 91, 95, 6, 34, 92, 25], ⟨167, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 0, 94, 24, 105, 104, 6], ⟨347, true, (21917/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [5, 1, 95, 25, 63, 101, 15], ⟨378, true, (155877/1000000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (155877/1000000)⟩, ⟨347, true, (21917/100000)⟩, ⟨167, true, (137307/1000000)⟩, ⟨17, true, (78861/500000)⟩, ⟨678, true, (69123/500000)⟩, ⟨67, true, (3697/25000)⟩, ⟨156, false, (272233/500000)⟩, ⟨356, true, (176263/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (155877/1000000)⟩, ⟨347, true, (21917/100000)⟩, ⟨17, true, (78861/500000)⟩, ⟨678, true, (69123/500000)⟩, ⟨67, true, (3697/25000)⟩, ⟨356, true, (176263/1000000)⟩, ⟨478, true, (30521/200000)⟩, ⟨27, true, (202057/1000000)⟩, ⟨26, true, (125949/1000000)⟩, ⟨16, true, (142301/1000000)⟩, ⟨679, true, (22851/200000)⟩, ⟨469, true, (174317/500000)⟩, ⟨269, true, (35727/200000)⟩, ⟨368, true, (115879/1000000)⟩, ⟨236, true, (124439/1000000)⟩, ⟨578, true, (17829/100000)⟩, ⟨179, true, (121303/1000000)⟩, ⟨568, true, (26273/100000)⟩, ⟨468, true, (77567/500000)⟩, ⟨456, true, (182109/1000000)⟩, ⟨157, true, (107039/1000000)⟩, ⟨378, false, (152177/500000)⟩, ⟨169, true, (188601/1000000)⟩, ⟨137, false, (497399/1000000)⟩, ⟨357, true, (33861/200000)⟩, ⟨78, false, (550191/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨134, false, (685441/1000000)⟩, ⟨59, true, (185261/1000000)⟩, ⟨156, true, (314331/1000000)⟩, ⟨139, true, (168513/500000)⟩, ⟨379, true, (155221/1000000)⟩, ⟨129, true, (130901/1000000)⟩, ⟨579, true, (102563/1000000)⟩, ⟨457, true, (122041/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨239, false, (635307/1000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨49, false, (39748743929/50000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (96079928977301/251000000000000)⟩, ⟨38, true, (524519227/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 36, 39, 42, 45, 56, 60, 61, 63, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 121, 122, 123, 124, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 60, 33, 15, 70, 68, 30], ⟨137, true, (9017/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [36, 61, 34, 16, 6, 14, 68], ⟨367, true, (1373/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [37, 62, 35, 17, 31, 63, 24], ⟨167, true, (155801/1000000)⟩⟩, ⟨.polynomial 68, [1, 65], ⟨35, true, (70969/100000)⟩⟩, ⟨.polynomial 69, [66, 7], ⟨58, true, (46131/62500)⟩⟩, ⟨.polynomial 70, [80, 15], ⟨249, true, (142821/200000)⟩⟩, ⟨.polynomial 71, [4, 68], ⟨135, true, (70969/100000)⟩⟩, ⟨.polynomial 72, [15, 92, 86], ⟨24, true, (311949/1000000)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (311949/1000000)⟩, ⟨135, true, (70969/100000)⟩, ⟨249, true, (142821/200000)⟩, ⟨58, true, (46131/62500)⟩, ⟨35, true, (70969/100000)⟩, ⟨167, true, (155801/1000000)⟩, ⟨367, true, (1373/12500)⟩, ⟨137, true, (9017/25000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [15, 92, 85], ⟨25, true, (388057/1000000)⟩⟩, ⟨.polynomial 73, [94, 91, 27], ⟨48, true, (170567/500000)⟩⟩, ⟨.polynomial 74, [94, 14, 72], ⟨56, true, (8347/25000)⟩⟩, ⟨.polynomial 75, [64, 0, 93], ⟨568, false, (212779/500000)⟩⟩, ⟨.polynomial 76, [21, 94, 73], ⟨18, true, (328301/1000000)⟩⟩, ⟨.polynomial 77, [27, 91, 18], ⟨235, true, (196851/500000)⟩⟩, ⟨.polynomial 78, [28, 89, 12], ⟨237, true, (327279/1000000)⟩⟩, ⟨.polynomial 79, [29, 27, 82], ⟨239, true, (198037/500000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (198037/500000)⟩, ⟨237, true, (327279/1000000)⟩, ⟨235, true, (196851/500000)⟩, ⟨18, true, (328301/1000000)⟩, ⟨568, false, (212779/500000)⟩, ⟨56, true, (8347/25000)⟩, ⟨48, true, (170567/500000)⟩, ⟨25, true, (388057/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [95, 94, 35], ⟨245, true, (368109/1000000)⟩⟩, ⟨.polynomial 80, [95, 91, 34], ⟨258, true, (44873/100000)⟩⟩, ⟨.polynomial 4, [19, 49, 82], ⟨349, true, (467391/1000000)⟩⟩, ⟨.polynomial 81, [43, 50, 52], ⟨359, true, (427089/1000000)⟩⟩, ⟨.polynomial 82, [89, 33, 81], ⟨138, true, (301879/1000000)⟩⟩, ⟨.polynomial 83, [90, 88, 43], ⟨139, true, (374601/1000000)⟩⟩, ⟨.polynomial 84, [56, 87, 42], ⟨145, true, (2013/6250)⟩⟩, ⟨.polynomial 85, [88, 87, 39], ⟨149, true, (307303/1000000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (307303/1000000)⟩, ⟨145, true, (2013/6250)⟩, ⟨139, true, (374601/1000000)⟩, ⟨138, true, (301879/1000000)⟩, ⟨359, true, (427089/1000000)⟩, ⟨349, true, (467391/1000000)⟩, ⟨258, true, (44873/100000)⟩, ⟨245, true, (368109/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [30, 88, 84], ⟨489, true, (67721/200000)⟩⟩, ⟨.polynomial 87, [45, 87, 22], ⟨156, true, (1112/3125)⟩⟩, ⟨.polynomial 88, [21, 109, 54, 13, 78], ⟨15, true, (19053/125000)⟩⟩, ⟨.polynomial 89, [19, 59, 115, 21, 76], ⟨29, true, (141849/1000000)⟩⟩, ⟨.polynomial 90, [13, 99, 109, 29, 49], ⟨234, true, (6679/40000)⟩⟩, ⟨.polynomial 8, [102, 8, 100, 22, 56], ⟨358, true, (87973/500000)⟩⟩, ⟨.polynomial 9, [101, 8, 11, 9, 57], ⟨389, true, (256671/1000000)⟩⟩, ⟨.polynomial 91, [24, 29, 55, 100, 54], ⟨356, true, (1507/8000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (1507/8000)⟩, ⟨389, true, (256671/1000000)⟩, ⟨358, true, (87973/500000)⟩, ⟨234, true, (6679/40000)⟩, ⟨29, true, (141849/1000000)⟩, ⟨15, true, (19053/125000)⟩, ⟨156, true, (1112/3125)⟩, ⟨489, true, (67721/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [3, 7, 26, 103, 75], ⟨248, true, (180757/1000000)⟩⟩, ⟨.polynomial 11, [105, 8, 104, 9, 76], ⟨148, true, (292983/1000000)⟩⟩, ⟨.polynomial 12, [30, 111, 118, 20, 93], ⟨357, true, (36113/200000)⟩⟩, ⟨.polynomial 13, [121, 112, 119, 18, 94], ⟨457, true, (122881/1000000)⟩⟩, ⟨.polynomial 14, [120, 18, 31, 113, 95], ⟨578, true, (194219/1000000)⟩⟩, ⟨.polynomial 93, [26, 50, 119, 5, 25], ⟨36, true, (66041/500000)⟩⟩, ⟨.polynomial 94, [27, 99, 120, 12, 26], ⟨16, true, (150729/1000000)⟩⟩, ⟨.polynomial 95, [123, 38, 41, 4, 65], ⟨157, true, (14469/125000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (14469/125000)⟩, ⟨16, true, (150729/1000000)⟩, ⟨36, true, (66041/500000)⟩, ⟨578, true, (194219/1000000)⟩, ⟨457, true, (122881/1000000)⟩, ⟨357, true, (36113/200000)⟩, ⟨148, true, (292983/1000000)⟩, ⟨248, true, (180757/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 96, [39, 104, 71, 105, 84], ⟨179, true, (128241/1000000)⟩⟩, ⟨.polynomial 21, [5, 101, 105, 4, 79], ⟨579, true, (108721/1000000)⟩⟩, ⟨.polynomial 22, [14, 18, 125, 36, 96], ⟨129, true, (34593/250000)⟩⟩, ⟨.polynomial 97, [27, 18, 37, 12, 86], ⟨289, true, (93327/200000)⟩⟩, ⟨.polynomial 23, [38, 104, 0, 108, 81], ⟨279, true, (57911/250000)⟩⟩, ⟨.polynomial 98, [114, 73, 112, 18, 23, 34, 102], ⟨169, true, (95513/500000)⟩⟩, ⟨.polynomial 99, [109, 8, 24, 35, 26, 7, 88], ⟨69, true, (3848/15625)⟩⟩, ⟨.polynomial 100, [110, 134, 25, 42, 27, 34, 89], ⟨89, true, (261801/500000)⟩⟩]
def state18 : List Endpoint := [⟨89, true, (261801/500000)⟩, ⟨69, true, (3848/15625)⟩, ⟨169, true, (95513/500000)⟩, ⟨279, true, (57911/250000)⟩, ⟨289, true, (93327/200000)⟩, ⟨129, true, (34593/250000)⟩, ⟨579, true, (108721/1000000)⟩, ⟨179, true, (128241/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨89, true, (261801/500000)⟩, ⟨69, true, (3848/15625)⟩, ⟨169, true, (95513/500000)⟩, ⟨279, true, (57911/250000)⟩, ⟨129, true, (34593/250000)⟩, ⟨579, true, (108721/1000000)⟩, ⟨179, true, (128241/1000000)⟩, ⟨157, true, (14469/125000)⟩, ⟨16, true, (150729/1000000)⟩, ⟨36, true, (66041/500000)⟩, ⟨578, true, (194219/1000000)⟩, ⟨457, true, (122881/1000000)⟩, ⟨357, true, (36113/200000)⟩, ⟨148, true, (292983/1000000)⟩, ⟨248, true, (180757/1000000)⟩, ⟨389, true, (256671/1000000)⟩, ⟨358, true, (87973/500000)⟩, ⟨15, true, (19053/125000)⟩, ⟨156, true, (1112/3125)⟩, ⟨489, true, (67721/200000)⟩, ⟨145, true, (2013/6250)⟩, ⟨138, true, (301879/1000000)⟩, ⟨359, true, (427089/1000000)⟩, ⟨349, true, (467391/1000000)⟩, ⟨258, true, (44873/100000)⟩, ⟨245, true, (368109/1000000)⟩, ⟨239, true, (198037/500000)⟩, ⟨237, true, (327279/1000000)⟩, ⟨235, true, (196851/500000)⟩, ⟨18, true, (328301/1000000)⟩, ⟨568, false, (212779/500000)⟩, ⟨56, true, (8347/25000)⟩, ⟨48, true, (170567/500000)⟩, ⟨25, true, (388057/1000000)⟩, ⟨24, true, (311949/1000000)⟩, ⟨135, true, (70969/100000)⟩, ⟨249, true, (142821/200000)⟩, ⟨58, true, (46131/62500)⟩, ⟨35, true, (70969/100000)⟩, ⟨167, true, (155801/1000000)⟩, ⟨367, true, (1373/12500)⟩, ⟨137, true, (9017/25000)⟩, ⟨378, true, (155877/1000000)⟩, ⟨469, true, (174317/500000)⟩, ⟨368, true, (115879/1000000)⟩, ⟨236, true, (124439/1000000)⟩, ⟨468, true, (77567/500000)⟩, ⟨78, false, (550191/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨134, false, (685441/1000000)⟩, ⟨379, true, (155221/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨239, false, (635307/1000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (96079928977301/251000000000000)⟩, ⟨38, true, (524519227/4000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 59, 61, 62, 66, 73, 74, 75, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [77, 99, 40, 37, 12, 94, 47], ⟨356, true, (200039/1000000)⟩⟩, ⟨.polynomial 29, [76, 26, 20, 90, 80, 25, 64], ⟨478, true, (80167/500000)⟩⟩, ⟨.polynomial 102, [81, 47, 52, 93, 25, 89, 62], ⟨269, true, (1857/10000)⟩⟩, ⟨.polynomial 103, [87, 0, 22, 48, 18, 94, 62], ⟨268, true, (12243/100000)⟩⟩, ⟨.polynomial 104, [79, 95, 23, 91, 83, 0, 58], ⟨269, true, (47489/250000)⟩⟩, ⟨.polynomial 105, [18, 31, 26, 41, 89, 9, 54], ⟨289, true, (251287/500000)⟩⟩, ⟨.polynomial 106, [20, 88, 25, 51, 42, 50, 67], ⟨346, true, (171601/1000000)⟩⟩, ⟨.polynomial 107, [38, 49, 101, 19, 44, 47, 55], ⟨568, true, (11191/40000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (11191/40000)⟩, ⟨346, true, (171601/1000000)⟩, ⟨289, true, (251287/500000)⟩, ⟨269, true, (47489/250000)⟩, ⟨268, true, (12243/100000)⟩, ⟨269, true, (1857/10000)⟩, ⟨478, true, (80167/500000)⟩, ⟨356, true, (200039/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 108, [33, 90, 98, 31, 99, 30, 75], ⟨456, true, (7393/40000)⟩⟩, ⟨.polynomial 109, [26, 7, 38, 20, 46, 89, 61], ⟨47, true, (169569/1000000)⟩⟩, ⟨.polynomial 110, [108, 86, 91, 18, 42, 28, 79], ⟨146, true, (6269/31250)⟩⟩, ⟨.polynomial 111, [95, 17, 30, 52, 26, 91, 70], ⟨178, true, (14511/62500)⟩⟩, ⟨.polynomial 112, [43, 0, 89, 41, 108, 88, 64], ⟨67, true, (29663/200000)⟩⟩, ⟨.polynomial 33, [29, 0, 50, 53, 112, 90, 85], ⟨678, true, (72859/500000)⟩⟩, ⟨.polynomial 113, [115, 6, 42, 108, 47, 58, 86], ⟨268, true, (131359/1000000)⟩⟩, ⟨.polynomial 114, [113, 91, 35, 109, 32, 61, 45], ⟨14, true, (52401/250000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (52401/250000)⟩, ⟨268, true, (131359/1000000)⟩, ⟨678, true, (72859/500000)⟩, ⟨67, true, (29663/200000)⟩, ⟨178, true, (14511/62500)⟩, ⟨146, true, (6269/31250)⟩, ⟨47, true, (169569/1000000)⟩, ⟨456, true, (7393/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 115, [29, 98, 37, 59, 100, 18, 65], ⟨689, true, (219213/1000000)⟩⟩, ⟨.polynomial 116, [34, 92, 46, 22, 54, 23, 69], ⟨79, true, (7347/40000)⟩⟩, ⟨.polynomial 36, [103, 93, 39, 97, 102, 24, 73], ⟨379, true, (41237/250000)⟩⟩, ⟨.polynomial 117, [52, 94, 108, 19, 115, 13, 70], ⟨27, true, (219511/1000000)⟩⟩, ⟨.polynomial 37, [51, 95, 97, 20, 116, 3, 71], ⟨67, true, (167119/1000000)⟩⟩, ⟨.polynomial 39, [1, 117, 110], ⟨25, true, (405511/1000000)⟩⟩, ⟨.polynomial 118, [12, 118, 33], ⟨45, true, (7709/20000)⟩⟩, ⟨.polynomial 119, [13, 5, 102], ⟨49, true, (111561/250000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (111561/250000)⟩, ⟨45, true, (7709/20000)⟩, ⟨25, true, (405511/1000000)⟩, ⟨67, true, (167119/1000000)⟩, ⟨27, true, (219511/1000000)⟩, ⟨379, true, (41237/250000)⟩, ⟨79, true, (7347/40000)⟩, ⟨689, true, (219213/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨49, true, (111561/250000)⟩, ⟨45, true, (7709/20000)⟩, ⟨25, true, (405511/1000000)⟩, ⟨67, true, (167119/1000000)⟩, ⟨27, true, (219511/1000000)⟩, ⟨379, true, (41237/250000)⟩, ⟨689, true, (219213/1000000)⟩, ⟨14, true, (52401/250000)⟩, ⟨268, true, (131359/1000000)⟩, ⟨678, true, (72859/500000)⟩, ⟨146, true, (6269/31250)⟩, ⟨47, true, (169569/1000000)⟩, ⟨456, true, (7393/40000)⟩, ⟨568, true, (11191/40000)⟩, ⟨346, true, (171601/1000000)⟩, ⟨269, true, (47489/250000)⟩, ⟨478, true, (80167/500000)⟩, ⟨356, true, (200039/1000000)⟩, ⟨69, true, (3848/15625)⟩, ⟨169, true, (95513/500000)⟩, ⟨279, true, (57911/250000)⟩, ⟨579, true, (108721/1000000)⟩, ⟨179, true, (128241/1000000)⟩, ⟨157, true, (14469/125000)⟩, ⟨16, true, (150729/1000000)⟩, ⟨36, true, (66041/500000)⟩, ⟨578, true, (194219/1000000)⟩, ⟨457, true, (122881/1000000)⟩, ⟨358, true, (87973/500000)⟩, ⟨15, true, (19053/125000)⟩, ⟨138, true, (301879/1000000)⟩, ⟨237, true, (327279/1000000)⟩, ⟨48, true, (170567/500000)⟩, ⟨24, true, (311949/1000000)⟩, ⟨135, true, (70969/100000)⟩, ⟨249, true, (142821/200000)⟩, ⟨58, true, (46131/62500)⟩, ⟨35, true, (70969/100000)⟩, ⟨167, true, (155801/1000000)⟩, ⟨367, true, (1373/12500)⟩, ⟨137, true, (9017/25000)⟩, ⟨378, true, (155877/1000000)⟩, ⟨236, true, (124439/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨245, false, (23336331779/40000000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨48, false, (258123637/502000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (274140377009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4082600293/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 40, 41, 45, 51, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [88, 3, 69], ⟨56, true, (353119/1000000)⟩⟩, ⟨.polynomial 120, [0, 62, 87], ⟨568, false, (406319/1000000)⟩⟩, ⟨.polynomial 44, [26, 88, 70], ⟨18, true, (336729/1000000)⟩⟩, ⟨.polynomial 45, [6, 89, 12], ⟨78, true, (405837/1000000)⟩⟩, ⟨.polynomial 121, [90, 22, 10], ⟨89, true, (111697/200000)⟩⟩, ⟨.polynomial 46, [47, 87, 22], ⟨235, true, (208739/500000)⟩⟩, ⟨.polynomial 122, [89, 88, 18], ⟨245, true, (14833/40000)⟩⟩, ⟨.polynomial 48, [88, 87, 30], ⟨125, true, (120723/250000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (120723/250000)⟩, ⟨245, true, (14833/40000)⟩, ⟨235, true, (208739/500000)⟩, ⟨89, true, (111697/200000)⟩, ⟨78, true, (405837/1000000)⟩, ⟨18, true, (336729/1000000)⟩, ⟨568, false, (406319/1000000)⟩, ⟨56, true, (353119/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 123, [90, 16, 21], ⟨258, true, (252067/500000)⟩⟩, ⟨.polynomial 49, [90, 29, 30], ⟨259, true, (86673/200000)⟩⟩, ⟨.polynomial 124, [18, 25, 16], ⟨289, true, (33783/62500)⟩⟩, ⟨.polynomial 125, [62, 28, 86], ⟨156, false, (105219/200000)⟩⟩, ⟨.polynomial 53, [87, 86, 31], ⟨139, true, (188513/500000)⟩⟩, ⟨.polynomial 54, [40, 85, 36], ⟨145, true, (331633/1000000)⟩⟩, ⟨.polynomial 55, [86, 85, 36], ⟨149, true, (314241/1000000)⟩⟩, ⟨.polynomial 56, [31, 86, 82], ⟨489, true, (173167/500000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (173167/500000)⟩, ⟨149, true, (314241/1000000)⟩, ⟨145, true, (331633/1000000)⟩, ⟨139, true, (188513/500000)⟩, ⟨156, false, (105219/200000)⟩, ⟨289, true, (33783/62500)⟩, ⟨259, true, (86673/200000)⟩, ⟨258, true, (252067/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [39, 85, 54], ⟨156, true, (364553/1000000)⟩⟩, ⟨.polynomial 58, [43, 38, 84], ⟨589, true, (19797/50000)⟩⟩, ⟨.polynomial 59, [51, 80], ⟨28, true, (77577/500000)⟩⟩, ⟨.polynomial 60, [16, 68], ⟨13, true, (94479/500000)⟩⟩, ⟨.polynomial 62, [10, 86], ⟨59, true, (9631/50000)⟩⟩, ⟨.polynomial 126, [15, 80], ⟨234, true, (179393/1000000)⟩⟩, ⟨.polynomial 66, [0], ⟨123, true, (179393/1000000)⟩⟩, ⟨.polynomial 67, [9], ⟨134, false, (668367/1000000)⟩⟩]
def state24 : List Endpoint := [⟨134, false, (668367/1000000)⟩, ⟨123, true, (179393/1000000)⟩, ⟨234, true, (179393/1000000)⟩, ⟨59, true, (9631/50000)⟩, ⟨13, true, (94479/500000)⟩, ⟨28, true, (77577/500000)⟩, ⟨589, true, (19797/50000)⟩, ⟨156, true, (364553/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [90, 105, 112, 28, 5, 85], ⟨78, false, (137013/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 106, 113, 29, 62, 19], ⟨357, true, (23057/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [92, 107, 114, 30, 6, 3, 77], ⟨137, false, (490759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [93, 108, 115, 31, 28, 20], ⟨457, true, (123761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [94, 109, 116, 32, 64, 19], ⟨578, true, (40657/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 46, 28, 54, 116, 16, 99], ⟨169, true, (2693/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [73, 69, 33, 55, 31, 108, 2], ⟨456, true, (12201/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [74, 70, 34, 56, 67, 59, 2], ⟨568, true, (148961/500000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (148961/500000)⟩, ⟨456, true, (12201/62500)⟩, ⟨169, true, (2693/12500)⟩, ⟨578, true, (40657/200000)⟩, ⟨457, true, (123761/1000000)⟩, ⟨137, false, (490759/1000000)⟩, ⟨357, true, (23057/125000)⟩, ⟨78, false, (137013/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [95, 106, 50, 57, 64, 108, 16], ⟨468, true, (33677/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [96, 107, 51, 58, 29, 74, 100], ⟨678, true, (152439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [95, 2, 120, 33, 95], ⟨56, false, (115379/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [96, 3, 121, 34, 64, 32], ⟨16, true, (78059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [97, 4, 122, 35, 96, 18], ⟨689, false, (361659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 3, 123, 40, 128, 68, 122], ⟨236, true, (26551/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [97, 7, 120, 121, 122, 30], ⟨126, true, (79163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [97, 49, 0, 122, 124, 115, 69], ⟨368, true, (118693/1000000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (118693/1000000)⟩, ⟨126, true, (79163/500000)⟩, ⟨236, true, (26551/200000)⟩, ⟨689, false, (361659/1000000)⟩, ⟨16, true, (78059/500000)⟩, ⟨56, false, (115379/250000)⟩, ⟨678, true, (152439/1000000)⟩, ⟨468, true, (33677/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨368, true, (118693/1000000)⟩, ⟨126, true, (79163/500000)⟩, ⟨236, true, (26551/200000)⟩, ⟨689, false, (361659/1000000)⟩, ⟨16, true, (78059/500000)⟩, ⟨56, false, (115379/250000)⟩, ⟨678, true, (152439/1000000)⟩, ⟨468, true, (33677/200000)⟩, ⟨568, true, (148961/500000)⟩, ⟨456, true, (12201/62500)⟩, ⟨169, true, (2693/12500)⟩, ⟨578, true, (40657/200000)⟩, ⟨457, true, (123761/1000000)⟩, ⟨137, false, (490759/1000000)⟩, ⟨357, true, (23057/125000)⟩, ⟨78, false, (137013/250000)⟩, ⟨134, false, (668367/1000000)⟩, ⟨234, true, (179393/1000000)⟩, ⟨59, true, (9631/50000)⟩, ⟨13, true, (94479/500000)⟩, ⟨28, true, (77577/500000)⟩, ⟨156, true, (364553/1000000)⟩, ⟨489, true, (173167/500000)⟩, ⟨149, true, (314241/1000000)⟩, ⟨139, true, (188513/500000)⟩, ⟨156, false, (105219/200000)⟩, ⟨289, true, (33783/62500)⟩, ⟨89, true, (111697/200000)⟩, ⟨18, true, (336729/1000000)⟩, ⟨568, false, (406319/1000000)⟩, ⟨56, true, (353119/1000000)⟩, ⟨49, true, (111561/250000)⟩, ⟨25, true, (405511/1000000)⟩, ⟨67, true, (167119/1000000)⟩, ⟨379, true, (41237/250000)⟩, ⟨14, true, (52401/250000)⟩, ⟨268, true, (131359/1000000)⟩, ⟨146, true, (6269/31250)⟩, ⟨47, true, (169569/1000000)⟩, ⟨346, true, (171601/1000000)⟩, ⟨356, true, (200039/1000000)⟩, ⟨279, true, (57911/250000)⟩, ⟨579, true, (108721/1000000)⟩, ⟨179, true, (128241/1000000)⟩, ⟨157, true, (14469/125000)⟩, ⟨358, true, (87973/500000)⟩, ⟨138, true, (301879/1000000)⟩, ⟨135, true, (70969/100000)⟩, ⟨249, true, (142821/200000)⟩, ⟨137, true, (9017/25000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨359, false, (335101/500000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 35, 37, 38, 39, 40, 42, 43, 45, 47, 48, 50, 51, 54, 57, 60, 61, 62, 63, 68, 70, 74, 75, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [62, 73, 36, 1, 48, 23, 22], ⟨469, true, (7519/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [63, 74, 37, 2, 42, 44, 73], ⟨679, true, (59291/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 46, 51, 16, 96, 34, 95], ⟨27, true, (57651/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [60, 45, 37, 17, 84, 81, 25], ⟨478, true, (162723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [57, 76, 80, 0, 39, 32, 94], ⟨17, true, (40923/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [58, 77, 81, 1, 36, 32], ⟨79, true, (197113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 78, 82, 2, 43, 79, 16], ⟨167, true, (7807/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [32, 0, 81, 51, 90, 89, 46], ⟨347, true, (14571/62500)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (14571/62500)⟩, ⟨167, true, (7807/50000)⟩, ⟨79, true, (197113/1000000)⟩, ⟨17, true, (40923/250000)⟩, ⟨478, true, (162723/1000000)⟩, ⟨27, true, (57651/250000)⟩, ⟨679, true, (59291/500000)⟩, ⟨469, true, (7519/20000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [33, 1, 82, 52, 53, 54, 8], ⟨378, true, (168067/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 81, 51, 20, 56, 55, 33], ⟨137, true, (390673/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 82, 52, 21, 50, 10, 89], ⟨367, true, (28569/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [62, 83, 53, 22, 32, 84, 21], ⟨167, true, (17669/100000)⟩⟩, ⟨.polynomial 68, [1, 86], ⟨35, true, (357063/500000)⟩⟩, ⟨.polynomial 69, [87, 19], ⟨58, true, (752289/1000000)⟩⟩, ⟨.polynomial 70, [98, 12], ⟨249, true, (22451/31250)⟩⟩, ⟨.polynomial 71, [4, 89], ⟨135, true, (357063/500000)⟩⟩]
def state28 : List Endpoint := [⟨135, true, (357063/500000)⟩, ⟨249, true, (22451/31250)⟩, ⟨58, true, (752289/1000000)⟩, ⟨35, true, (357063/500000)⟩, ⟨167, true, (17669/100000)⟩, ⟨367, true, (28569/250000)⟩, ⟨137, true, (390673/1000000)⟩, ⟨378, true, (168067/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [13, 107, 101], ⟨25, true, (104151/250000)⟩⟩, ⟨.polynomial 127, [55, 108, 29], ⟨45, true, (38633/100000)⟩⟩, ⟨.polynomial 73, [110, 107, 25], ⟨48, true, (70877/200000)⟩⟩, ⟨.polynomial 128, [57, 13, 95], ⟨49, true, (229841/500000)⟩⟩, ⟨.polynomial 76, [24, 109, 93], ⟨18, true, (171059/500000)⟩⟩, ⟨.polynomial 77, [23, 107, 61], ⟨235, true, (212897/500000)⟩⟩, ⟨.polynomial 78, [24, 106, 11], ⟨237, true, (340031/1000000)⟩⟩, ⟨.polynomial 1, [110, 109, 32], ⟨245, true, (11913/31250)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (11913/31250)⟩, ⟨237, true, (340031/1000000)⟩, ⟨235, true, (212897/500000)⟩, ⟨18, true, (171059/500000)⟩, ⟨49, true, (229841/500000)⟩, ⟨48, true, (70877/200000)⟩, ⟨45, true, (38633/100000)⟩, ⟨25, true, (104151/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [110, 60, 32], ⟨258, true, (522281/1000000)⟩⟩, ⟨.polynomial 4, [17, 59, 101], ⟨349, true, (122771/250000)⟩⟩, ⟨.polynomial 81, [40, 60, 68], ⟨359, true, (733/1600)⟩⟩, ⟨.polynomial 82, [107, 27, 100], ⟨138, true, (304693/1000000)⟩⟩, ⟨.polynomial 83, [108, 107, 38], ⟨139, true, (2509/6250)⟩⟩, ⟨.polynomial 86, [25, 105, 101], ⟨489, true, (348723/1000000)⟩⟩, ⟨.polynomial 87, [74, 104, 18], ⟨156, true, (192721/500000)⟩⟩, ⟨.polynomial 129, [42, 73, 103], ⟨589, true, (202503/500000)⟩⟩]
def state30 : List Endpoint := [⟨589, true, (202503/500000)⟩, ⟨156, true, (192721/500000)⟩, ⟨489, true, (348723/1000000)⟩, ⟨139, true, (2509/6250)⟩, ⟨138, true, (304693/1000000)⟩, ⟨359, true, (733/1600)⟩, ⟨349, true, (122771/250000)⟩, ⟨258, true, (522281/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨589, true, (202503/500000)⟩, ⟨156, true, (192721/500000)⟩, ⟨489, true, (348723/1000000)⟩, ⟨139, true, (2509/6250)⟩, ⟨138, true, (304693/1000000)⟩, ⟨359, true, (733/1600)⟩, ⟨349, true, (122771/250000)⟩, ⟨258, true, (522281/1000000)⟩, ⟨245, true, (11913/31250)⟩, ⟨237, true, (340031/1000000)⟩, ⟨235, true, (212897/500000)⟩, ⟨18, true, (171059/500000)⟩, ⟨49, true, (229841/500000)⟩, ⟨48, true, (70877/200000)⟩, ⟨45, true, (38633/100000)⟩, ⟨25, true, (104151/250000)⟩, ⟨135, true, (357063/500000)⟩, ⟨249, true, (22451/31250)⟩, ⟨58, true, (752289/1000000)⟩, ⟨35, true, (357063/500000)⟩, ⟨167, true, (17669/100000)⟩, ⟨367, true, (28569/250000)⟩, ⟨137, true, (390673/1000000)⟩, ⟨378, true, (168067/1000000)⟩, ⟨17, true, (40923/250000)⟩, ⟨469, true, (7519/20000)⟩, ⟨368, true, (118693/1000000)⟩, ⟨236, true, (26551/200000)⟩, ⟨689, false, (361659/1000000)⟩, ⟨56, false, (115379/250000)⟩, ⟨468, true, (33677/200000)⟩, ⟨568, true, (148961/500000)⟩, ⟨169, true, (2693/12500)⟩, ⟨137, false, (490759/1000000)⟩, ⟨357, true, (23057/125000)⟩, ⟨78, false, (137013/250000)⟩, ⟨134, false, (668367/1000000)⟩, ⟨234, true, (179393/1000000)⟩, ⟨59, true, (9631/50000)⟩, ⟨13, true, (94479/500000)⟩, ⟨28, true, (77577/500000)⟩, ⟨149, true, (314241/1000000)⟩, ⟨289, true, (33783/62500)⟩, ⟨568, false, (406319/1000000)⟩, ⟨56, true, (353119/1000000)⟩, ⟨67, true, (167119/1000000)⟩, ⟨379, true, (41237/250000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨347, false, (187812525022407/502000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨259, false, (335101/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨89, false, (42468345223/50000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 31, 32, 34, 35, 37, 39, 40, 42, 45, 46, 47, 48, 49, 50, 51, 52, 55, 58, 61, 62, 65, 66, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 88, [18, 86, 38, 11, 62], ⟨15, true, (39989/250000)⟩⟩, ⟨.polynomial 130, [91, 23, 40, 10, 48], ⟨123, true, (4693/25000)⟩⟩, ⟨.polynomial 8, [81, 6, 79, 18, 38], ⟨358, true, (181819/1000000)⟩⟩, ⟨.polynomial 9, [80, 6, 9, 7, 39], ⟨389, true, (69933/250000)⟩⟩, ⟨.polynomial 91, [20, 25, 38, 80, 37], ⟨356, true, (201243/1000000)⟩⟩, ⟨.polynomial 92, [42, 7, 22, 82, 60], ⟨248, true, (190199/1000000)⟩⟩, ⟨.polynomial 11, [84, 8, 83, 47, 61], ⟨148, true, (301431/1000000)⟩⟩, ⟨.polynomial 12, [26, 88, 94, 17, 74], ⟨357, true, (186543/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (186543/1000000)⟩, ⟨148, true, (301431/1000000)⟩, ⟨248, true, (190199/1000000)⟩, ⟨356, true, (201243/1000000)⟩, ⟨389, true, (69933/250000)⟩, ⟨358, true, (181819/1000000)⟩, ⟨123, true, (4693/25000)⟩, ⟨15, true, (39989/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [22, 89, 95, 16, 75], ⟨457, true, (25121/200000)⟩⟩, ⟨.polynomial 131, [96, 40, 27, 79, 38], ⟨578, true, (211627/1000000)⟩⟩, ⟨.polynomial 93, [54, 36, 95, 5, 53], ⟨36, true, (149213/1000000)⟩⟩, ⟨.polynomial 94, [55, 80, 96, 12, 54], ⟨16, true, (42261/250000)⟩⟩, ⟨.polynomial 95, [99, 34, 36, 4, 59], ⟨157, true, (31199/250000)⟩⟩, ⟨.polynomial 96, [35, 85, 59, 86, 69], ⟨179, true, (69057/500000)⟩⟩, ⟨.polynomial 21, [5, 82, 86, 4, 65], ⟨579, true, (115623/1000000)⟩⟩, ⟨.polynomial 132, [55, 12, 33, 99, 75], ⟨38, true, (82/625)⟩⟩]
def state32 : List Endpoint := [⟨38, true, (82/625)⟩, ⟨579, true, (115623/1000000)⟩, ⟨179, true, (69057/500000)⟩, ⟨157, true, (31199/250000)⟩, ⟨16, true, (42261/250000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨578, true, (211627/1000000)⟩, ⟨457, true, (25121/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [33, 84, 58, 88, 66], ⟨279, true, (246989/1000000)⟩⟩, ⟨.polynomial 99, [88, 6, 20, 61, 22, 5, 71], ⟨69, true, (284539/1000000)⟩⟩, ⟨.polynomial 100, [89, 2, 21, 36, 23, 29, 72], ⟨89, true, (143729/250000)⟩⟩, ⟨.polynomial 101, [89, 3, 40, 37, 11, 104, 54], ⟨356, true, (10539/50000)⟩⟩, ⟨.polynomial 29, [88, 28, 22, 101, 92, 27, 79], ⟨478, true, (173763/1000000)⟩⟩, ⟨.polynomial 102, [93, 48, 67, 104, 27, 101, 77], ⟨269, true, (98037/500000)⟩⟩, ⟨.polynomial 103, [99, 0, 24, 49, 18, 105, 77], ⟨268, true, (26623/200000)⟩⟩, ⟨.polynomial 104, [91, 106, 25, 103, 95, 0, 74], ⟨269, true, (197089/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, true, (197089/1000000)⟩, ⟨268, true, (26623/200000)⟩, ⟨269, true, (98037/500000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨356, true, (10539/50000)⟩, ⟨89, true, (143729/250000)⟩, ⟨69, true, (284539/1000000)⟩, ⟨279, true, (246989/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 133, [39, 46, 105, 63, 111, 22, 78], ⟨27, true, (120729/500000)⟩⟩, ⟨.polynomial 106, [19, 100, 27, 52, 42, 51, 82], ⟨346, true, (180757/1000000)⟩⟩, ⟨.polynomial 107, [70, 49, 111, 18, 44, 47, 73], ⟨568, true, (303581/1000000)⟩⟩, ⟨.polynomial 109, [26, 6, 38, 18, 45, 100, 76], ⟨47, true, (178853/1000000)⟩⟩, ⟨.polynomial 134, [118, 48, 37, 16, 3, 104, 75], ⟨126, true, (179851/1000000)⟩⟩, ⟨.polynomial 110, [43, 98, 103, 17, 42, 30, 92], ⟨146, true, (220831/1000000)⟩⟩, ⟨.polynomial 33, [27, 75, 48, 51, 14, 100, 95], ⟨678, true, (7847/50000)⟩⟩, ⟨.polynomial 113, [121, 4, 41, 116, 46, 57, 96], ⟨268, true, (5727/40000)⟩⟩]
def state34 : List Endpoint := [⟨268, true, (5727/40000)⟩, ⟨678, true, (7847/50000)⟩, ⟨146, true, (220831/1000000)⟩, ⟨126, true, (179851/1000000)⟩, ⟨47, true, (178853/1000000)⟩, ⟨568, true, (303581/1000000)⟩, ⟨346, true, (180757/1000000)⟩, ⟨27, true, (120729/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨268, true, (5727/40000)⟩, ⟨678, true, (7847/50000)⟩, ⟨146, true, (220831/1000000)⟩, ⟨126, true, (179851/1000000)⟩, ⟨47, true, (178853/1000000)⟩, ⟨568, true, (303581/1000000)⟩, ⟨346, true, (180757/1000000)⟩, ⟨27, true, (120729/500000)⟩, ⟨269, true, (197089/1000000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨356, true, (10539/50000)⟩, ⟨89, true, (143729/250000)⟩, ⟨69, true, (284539/1000000)⟩, ⟨279, true, (246989/1000000)⟩, ⟨38, true, (82/625)⟩, ⟨579, true, (115623/1000000)⟩, ⟨179, true, (69057/500000)⟩, ⟨157, true, (31199/250000)⟩, ⟨16, true, (42261/250000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨457, true, (25121/200000)⟩, ⟨148, true, (301431/1000000)⟩, ⟨248, true, (190199/1000000)⟩, ⟨358, true, (181819/1000000)⟩, ⟨589, true, (202503/500000)⟩, ⟨489, true, (348723/1000000)⟩, ⟨139, true, (2509/6250)⟩, ⟨138, true, (304693/1000000)⟩, ⟨245, true, (11913/31250)⟩, ⟨237, true, (340031/1000000)⟩, ⟨49, true, (229841/500000)⟩, ⟨48, true, (70877/200000)⟩, ⟨135, true, (357063/500000)⟩, ⟨249, true, (22451/31250)⟩, ⟨35, true, (357063/500000)⟩, ⟨167, true, (17669/100000)⟩, ⟨367, true, (28569/250000)⟩, ⟨137, true, (390673/1000000)⟩, ⟨378, true, (168067/1000000)⟩, ⟨469, true, (7519/20000)⟩, ⟨236, true, (26551/200000)⟩, ⟨689, false, (361659/1000000)⟩, ⟨468, true, (33677/200000)⟩, ⟨169, true, (2693/12500)⟩, ⟨134, false, (668367/1000000)⟩, ⟨149, true, (314241/1000000)⟩, ⟨56, true, (353119/1000000)⟩, ⟨37, false, (535819/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨148, false, (16526829606329/31375000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨289, false, (82572508751/100000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨34, false, (154920071022699/251000000000000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 32, 34, 35, 36, 40, 41, 44, 45, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 62, 64, 68, 73, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 135, [45, 82, 83, 42, 30, 66, 41], ⟨14, true, (30289/125000)⟩⟩, ⟨.polynomial 136, [75, 9, 23, 73, 82, 40, 42], ⟨234, true, (39253/200000)⟩⟩, ⟨.polynomial 115, [23, 74, 29, 41, 76, 45, 46], ⟨689, true, (121653/500000)⟩⟩, ⟨.polynomial 36, [78, 68, 30, 72, 77, 19, 55], ⟨379, true, (41797/250000)⟩⟩, ⟨.polynomial 37, [50, 69, 71, 15, 88, 1, 52], ⟨67, true, (18181/100000)⟩⟩, ⟨.polynomial 137, [33, 2, 84, 30, 85, 29, 61], ⟨456, true, (197219/1000000)⟩⟩, ⟨.polynomial 39, [13, 90, 84], ⟨25, true, (213729/500000)⟩⟩, ⟨.polynomial 40, [54, 2, 43], ⟨36, false, (239733/1000000)⟩⟩]
def state35 : List Endpoint := [⟨36, false, (239733/1000000)⟩, ⟨25, true, (213729/500000)⟩, ⟨456, true, (197219/1000000)⟩, ⟨67, true, (18181/100000)⟩, ⟨379, true, (41797/250000)⟩, ⟨689, true, (121653/500000)⟩, ⟨234, true, (39253/200000)⟩, ⟨14, true, (30289/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [27, 3, 44], ⟨37, true, (445299/1000000)⟩⟩, ⟨.polynomial 118, [13, 93, 29], ⟨45, true, (198729/500000)⟩⟩, ⟨.polynomial 43, [94, 5, 77], ⟨56, true, (36781/100000)⟩⟩, ⟨.polynomial 120, [71, 93, 16], ⟨56, false, (455857/1000000)⟩⟩, ⟨.polynomial 120, [1, 94, 17], ⟨58, true, (764391/1000000)⟩⟩, ⟨.polynomial 120, [2, 73, 95], ⟨568, false, (97907/250000)⟩⟩, ⟨.polynomial 44, [32, 96, 80], ⟨18, true, (88761/250000)⟩⟩, ⟨.polynomial 45, [10, 97, 16], ⟨78, true, (1727/4000)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (1727/4000)⟩, ⟨18, true, (88761/250000)⟩, ⟨568, false, (97907/250000)⟩, ⟨58, true, (764391/1000000)⟩, ⟨56, false, (455857/1000000)⟩, ⟨56, true, (36781/100000)⟩, ⟨45, true, (198729/500000)⟩, ⟨37, true, (445299/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 121, [98, 28, 13], ⟨89, true, (124169/200000)⟩⟩, ⟨.polynomial 46, [57, 96, 27], ⟨235, true, (87307/200000)⟩⟩, ⟨.polynomial 122, [98, 97, 12], ⟨245, true, (383219/1000000)⟩⟩, ⟨.polynomial 123, [98, 19, 24], ⟨258, true, (134939/250000)⟩⟩, ⟨.polynomial 49, [98, 33, 35], ⟨259, true, (113903/250000)⟩⟩, ⟨.polynomial 54, [41, 91, 38], ⟨145, true, (343401/1000000)⟩⟩, ⟨.polynomial 55, [92, 91, 38], ⟨149, true, (162057/500000)⟩⟩, ⟨.polynomial 56, [32, 92, 88], ⟨489, true, (359763/1000000)⟩⟩]
def state37 : List Endpoint := [⟨489, true, (359763/1000000)⟩, ⟨149, true, (162057/500000)⟩, ⟨145, true, (343401/1000000)⟩, ⟨259, true, (113903/250000)⟩, ⟨258, true, (134939/250000)⟩, ⟨245, true, (383219/1000000)⟩, ⟨235, true, (87307/200000)⟩, ⟨89, true, (124169/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 57, [41, 91, 59], ⟨156, true, (197243/500000)⟩⟩, ⟨.polynomial 60, [10, 78], ⟨13, true, (49809/250000)⟩⟩, ⟨.polynomial 62, [5, 90], ⟨59, true, (202509/1000000)⟩⟩, ⟨.polynomial 66, [25], ⟨123, true, (39253/200000)⟩⟩, ⟨.polynomial 67, [6], ⟨134, false, (656599/1000000)⟩⟩, ⟨.polynomial 138, [61], ⟨345, false, (142937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 108, 114, 37, 64, 12], ⟨357, true, (188301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [95, 109, 115, 38, 5, 3, 85], ⟨137, false, (121579/250000)⟩⟩]
def state38 : List Endpoint := [⟨137, false, (121579/250000)⟩, ⟨357, true, (188301/1000000)⟩, ⟨345, false, (142937/500000)⟩, ⟨134, false, (656599/1000000)⟩, ⟨123, true, (39253/200000)⟩, ⟨59, true, (202509/1000000)⟩, ⟨13, true, (49809/250000)⟩, ⟨156, true, (197243/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [96, 110, 116, 39, 22, 13], ⟨457, true, (63877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [97, 111, 117, 40, 20, 13], ⟨578, true, (106709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 44, 23, 53, 117, 60, 102], ⟨169, true, (28937/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [97, 4, 119, 26, 98, 5], ⟨347, false, (73403/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [83, 72, 31, 55, 10, 4], ⟨136, false, (175093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [84, 73, 32, 56, 27, 113, 4], ⟨456, true, (6353/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [85, 74, 33, 57, 25, 61, 4], ⟨568, true, (62973/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [100, 111, 51, 58, 70, 113, 15], ⟨468, true, (89243/500000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (89243/500000)⟩, ⟨568, true, (62973/200000)⟩, ⟨456, true, (6353/31250)⟩, ⟨136, false, (175093/1000000)⟩, ⟨347, false, (73403/200000)⟩, ⟨169, true, (28937/125000)⟩, ⟨578, true, (106709/500000)⟩, ⟨457, true, (63877/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨468, true, (89243/500000)⟩, ⟨568, true, (62973/200000)⟩, ⟨456, true, (6353/31250)⟩, ⟨136, false, (175093/1000000)⟩, ⟨347, false, (73403/200000)⟩, ⟨169, true, (28937/125000)⟩, ⟨457, true, (63877/500000)⟩, ⟨134, false, (656599/1000000)⟩, ⟨59, true, (202509/1000000)⟩, ⟨13, true, (49809/250000)⟩, ⟨156, true, (197243/500000)⟩, ⟨489, true, (359763/1000000)⟩, ⟨149, true, (162057/500000)⟩, ⟨89, true, (124169/200000)⟩, ⟨78, true, (1727/4000)⟩, ⟨18, true, (88761/250000)⟩, ⟨568, false, (97907/250000)⟩, ⟨58, true, (764391/1000000)⟩, ⟨56, false, (455857/1000000)⟩, ⟨56, true, (36781/100000)⟩, ⟨36, false, (239733/1000000)⟩, ⟨25, true, (213729/500000)⟩, ⟨67, true, (18181/100000)⟩, ⟨379, true, (41797/250000)⟩, ⟨689, true, (121653/500000)⟩, ⟨14, true, (30289/125000)⟩, ⟨268, true, (5727/40000)⟩, ⟨146, true, (220831/1000000)⟩, ⟨126, true, (179851/1000000)⟩, ⟨47, true, (178853/1000000)⟩, ⟨346, true, (180757/1000000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨356, true, (10539/50000)⟩, ⟨69, true, (284539/1000000)⟩, ⟨38, true, (82/625)⟩, ⟨579, true, (115623/1000000)⟩, ⟨157, true, (31199/250000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨358, true, (181819/1000000)⟩, ⟨139, true, (2509/6250)⟩, ⟨138, true, (304693/1000000)⟩, ⟨237, true, (340031/1000000)⟩, ⟨135, true, (357063/500000)⟩, ⟨249, true, (22451/31250)⟩, ⟨35, true, (357063/500000)⟩, ⟨167, true, (17669/100000)⟩, ⟨367, true, (28569/250000)⟩, ⟨137, true, (390673/1000000)⟩, ⟨378, true, (168067/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨158, false, (78683791733/100000000000)⟩, ⟨489, false, (11898428886939/25100000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨128, false, (684956155801/1000000000000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨39, false, (93747563449/125000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 11, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 36, 37, 39, 40, 42, 43, 44, 46, 49, 50, 52, 54, 55, 57, 59, 63, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [60, 70, 33, 37, 14, 48, 63], ⟨678, true, (81743/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [19, 66, 23, 83, 62, 21], ⟨37, false, (533817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [20, 67, 24, 84, 46, 34], ⟨357, true, (188691/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [21, 68, 25, 85, 12, 57, 6], ⟨137, false, (29999/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [22, 69, 26, 86, 21, 5], ⟨578, true, (11009/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [23, 70, 27, 87, 20, 55, 69], ⟨178, false, (74877/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [24, 71, 28, 88, 86, 22], ⟨678, false, (106431/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 8, 87, 26, 66], ⟨56, false, (444573/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, false, (444573/1000000)⟩, ⟨678, false, (106431/500000)⟩, ⟨178, false, (74877/200000)⟩, ⟨578, true, (11009/50000)⟩, ⟨137, false, (29999/62500)⟩, ⟨357, true, (188691/1000000)⟩, ⟨37, false, (533817/1000000)⟩, ⟨678, true, (81743/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [67, 9, 88, 27, 16, 21], ⟨69, true, (11599/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 10, 89, 28, 70, 47], ⟨356, false, (74469/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [69, 5, 24, 92, 69], ⟨78, false, (269629/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 10, 91, 33, 96, 52, 90], ⟨236, true, (67801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 39, 40, 90, 91, 84, 52], ⟨368, true, (119039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [69, 77, 39, 41, 56, 25, 24], ⟨469, true, (387013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 50, 61, 11, 99, 35, 98], ⟨27, true, (126257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [69, 51, 62, 12, 69], ⟨157, false, (23977/100000)⟩⟩]
def state41 : List Endpoint := [⟨157, false, (23977/100000)⟩, ⟨27, true, (126257/500000)⟩, ⟨469, true, (387013/1000000)⟩, ⟨368, true, (119039/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨78, false, (269629/500000)⟩, ⟨356, false, (74469/250000)⟩, ⟨69, true, (11599/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 61, 62, 87, 70, 0], ⟨156, false, (511857/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [68, 80, 84, 48, 42, 32, 98], ⟨17, true, (86851/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 6,9, true⟩, [69, 81, 85, 49, 4, 42], ⟨679, true, (123659/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 64, 84, 55, 93, 92, 49], ⟨347, true, (239551/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 65, 85, 56, 58, 60, 7], ⟨378, true, (87221/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 84, 56, 16, 63, 61, 60], ⟨137, true, (80759/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 85, 57, 17, 54, 9, 92], ⟨367, true, (58153/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [72, 86, 58, 18, 33, 87, 28], ⟨167, true, (190689/1000000)⟩⟩]
def state42 : List Endpoint := [⟨167, true, (190689/1000000)⟩, ⟨367, true, (58153/500000)⟩, ⟨137, true, (80759/200000)⟩, ⟨378, true, (87221/500000)⟩, ⟨347, true, (239551/1000000)⟩, ⟨679, true, (123659/1000000)⟩, ⟨17, true, (86851/500000)⟩, ⟨156, false, (511857/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨167, true, (190689/1000000)⟩, ⟨367, true, (58153/500000)⟩, ⟨137, true, (80759/200000)⟩, ⟨378, true, (87221/500000)⟩, ⟨347, true, (239551/1000000)⟩, ⟨679, true, (123659/1000000)⟩, ⟨17, true, (86851/500000)⟩, ⟨27, true, (126257/500000)⟩, ⟨469, true, (387013/1000000)⟩, ⟨368, true, (119039/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨78, false, (269629/500000)⟩, ⟨356, false, (74469/250000)⟩, ⟨69, true, (11599/40000)⟩, ⟨56, false, (444573/1000000)⟩, ⟨678, false, (106431/500000)⟩, ⟨178, false, (74877/200000)⟩, ⟨357, true, (188691/1000000)⟩, ⟨37, false, (533817/1000000)⟩, ⟨468, true, (89243/500000)⟩, ⟨568, true, (62973/200000)⟩, ⟨456, true, (6353/31250)⟩, ⟨347, false, (73403/200000)⟩, ⟨169, true, (28937/125000)⟩, ⟨457, true, (63877/500000)⟩, ⟨134, false, (656599/1000000)⟩, ⟨489, true, (359763/1000000)⟩, ⟨149, true, (162057/500000)⟩, ⟨568, false, (97907/250000)⟩, ⟨56, true, (36781/100000)⟩, ⟨67, true, (18181/100000)⟩, ⟨379, true, (41797/250000)⟩, ⟨689, true, (121653/500000)⟩, ⟨47, true, (178853/1000000)⟩, ⟨356, true, (10539/50000)⟩, ⟨38, true, (82/625)⟩, ⟨579, true, (115623/1000000)⟩, ⟨157, true, (31199/250000)⟩, ⟨36, true, (149213/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨478, false, (136166166493543/502000000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨349, false, (170728660779419/251000000000000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨25, false, (568300001727/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (252073165013/500000000000)⟩, ⟨345, true, (90433/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 28, 29, 30, 31, 35, 36, 40, 43, 46, 47, 48, 53, 56, 58, 59, 60, 61, 73, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [7, 68, 62], ⟨25, true, (219257/500000)⟩⟩, ⟨.polynomial 139, [39, 30, 35], ⟨35, true, (727803/1000000)⟩⟩, ⟨.polynomial 140, [40, 32, 3], ⟨37, true, (447329/1000000)⟩⟩, ⟨.polynomial 127, [36, 71, 27], ⟨45, true, (399607/1000000)⟩⟩, ⟨.polynomial 73, [73, 70, 23], ⟨48, true, (182243/500000)⟩⟩, ⟨.polynomial 74, [19, 73, 56], ⟨67, false, (258573/1000000)⟩⟩, ⟨.polynomial 75, [35, 72, 26], ⟨58, true, (31027/40000)⟩⟩, ⟨.polynomial 141, [73, 20, 39], ⟨89, true, (626281/1000000)⟩⟩]
def state43 : List Endpoint := [⟨89, true, (626281/1000000)⟩, ⟨58, true, (31027/40000)⟩, ⟨67, false, (258573/1000000)⟩, ⟨48, true, (182243/500000)⟩, ⟨45, true, (399607/1000000)⟩, ⟨37, true, (447329/1000000)⟩, ⟨35, true, (727803/1000000)⟩, ⟨25, true, (219257/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [18, 69, 9], ⟨237, true, (86227/250000)⟩⟩, ⟨.polynomial 1, [73, 72, 30], ⟨245, true, (24331/62500)⟩⟩, ⟨.polynomial 4, [14, 41, 63], ⟨349, true, (499739/1000000)⟩⟩, ⟨.polynomial 142, [28, 13, 48], ⟨135, true, (358641/500000)⟩⟩, ⟨.polynomial 81, [29, 43, 48], ⟨359, true, (235751/500000)⟩⟩, ⟨.polynomial 82, [70, 22, 63], ⟨138, true, (305039/1000000)⟩⟩, ⟨.polynomial 83, [71, 70, 37], ⟨139, true, (52187/125000)⟩⟩, ⟨.polynomial 87, [52, 66, 15], ⟨156, true, (81697/200000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (81697/200000)⟩, ⟨139, true, (52187/125000)⟩, ⟨138, true, (305039/1000000)⟩, ⟨359, true, (235751/500000)⟩, ⟨135, true, (358641/500000)⟩, ⟨349, true, (499739/1000000)⟩, ⟨245, true, (24331/62500)⟩, ⟨237, true, (86227/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 143, [86, 9, 15, 51, 63], ⟨28, true, (79151/500000)⟩⟩, ⟨.polynomial 144, [15, 18, 55, 34, 35], ⟨356, true, (105657/500000)⟩⟩, ⟨.polynomial 8, [78, 4, 76, 6, 43], ⟨358, true, (9281/50000)⟩⟩, ⟨.polynomial 9, [77, 4, 8, 5, 44], ⟨389, true, (291299/1000000)⟩⟩, ⟨.polynomial 11, [79, 46, 78, 47, 63], ⟨148, true, (310963/1000000)⟩⟩, ⟨.polynomial 13, [17, 83, 89, 11, 69], ⟨457, true, (1291/10000)⟩⟩, ⟨.polynomial 145, [20, 73, 90, 4, 36], ⟨357, true, (196453/1000000)⟩⟩, ⟨.polynomial 131, [91, 43, 16, 74, 37], ⟨578, true, (228129/1000000)⟩⟩]
def state45 : List Endpoint := [⟨578, true, (228129/1000000)⟩, ⟨357, true, (196453/1000000)⟩, ⟨457, true, (1291/10000)⟩, ⟨148, true, (310963/1000000)⟩, ⟨389, true, (291299/1000000)⟩, ⟨358, true, (9281/50000)⟩, ⟨356, true, (105657/500000)⟩, ⟨28, true, (79151/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 146, [62, 75, 53, 25, 18], ⟨356, true, (219107/1000000)⟩⟩, ⟨.polynomial 93, [54, 34, 91, 0, 53], ⟨36, true, (16383/100000)⟩⟩, ⟨.polynomial 94, [55, 76, 92, 10, 54], ⟨16, true, (92173/500000)⟩⟩, ⟨.polynomial 95, [95, 29, 33, 4, 45], ⟨157, true, (134273/1000000)⟩⟩, ⟨.polynomial 20, [25, 79, 96, 29, 22], ⟨357, true, (1267/6250)⟩⟩, ⟨.polynomial 96, [31, 82, 60, 83, 51], ⟨179, true, (36171/250000)⟩⟩, ⟨.polynomial 147, [32, 79, 33, 0, 46], ⟨379, true, (4193/25000)⟩⟩, ⟨.polynomial 21, [9, 80, 84, 7, 71], ⟨579, true, (122479/1000000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (122479/1000000)⟩, ⟨379, true, (4193/25000)⟩, ⟨179, true, (36171/250000)⟩, ⟨357, true, (1267/6250)⟩, ⟨157, true, (134273/1000000)⟩, ⟨16, true, (92173/500000)⟩, ⟨36, true, (16383/100000)⟩, ⟨356, true, (219107/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨579, true, (122479/1000000)⟩, ⟨379, true, (4193/25000)⟩, ⟨357, true, (1267/6250)⟩, ⟨157, true, (134273/1000000)⟩, ⟨16, true, (92173/500000)⟩, ⟨36, true, (16383/100000)⟩, ⟨578, true, (228129/1000000)⟩, ⟨148, true, (310963/1000000)⟩, ⟨389, true, (291299/1000000)⟩, ⟨358, true, (9281/50000)⟩, ⟨28, true, (79151/500000)⟩, ⟨156, true, (81697/200000)⟩, ⟨139, true, (52187/125000)⟩, ⟨138, true, (305039/1000000)⟩, ⟨359, true, (235751/500000)⟩, ⟨237, true, (86227/250000)⟩, ⟨89, true, (626281/1000000)⟩, ⟨58, true, (31027/40000)⟩, ⟨48, true, (182243/500000)⟩, ⟨45, true, (399607/1000000)⟩, ⟨25, true, (219257/500000)⟩, ⟨167, true, (190689/1000000)⟩, ⟨367, true, (58153/500000)⟩, ⟨137, true, (80759/200000)⟩, ⟨378, true, (87221/500000)⟩, ⟨679, true, (123659/1000000)⟩, ⟨469, true, (387013/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨78, false, (269629/500000)⟩, ⟨356, false, (74469/250000)⟩, ⟨678, false, (106431/500000)⟩, ⟨37, false, (533817/1000000)⟩, ⟨134, false, (656599/1000000)⟩, ⟨568, false, (97907/250000)⟩, ⟨56, true, (36781/100000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨258, false, (29930540521/40000000000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨58, false, (426218646033/500000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 5, 6, 8, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 25, 27, 28, 31, 32, 33, 34, 35, 37, 40, 42, 43, 44, 47, 50, 57, 60, 61, 71, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 89, 90, 94, 96, 97, 98, 99, 100, 102] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 132, [10, 9, 17, 52, 38], ⟨38, true, (33919/250000)⟩⟩, ⟨.polynomial 101, [45, 0, 23, 18, 3, 54, 29], ⟨356, true, (45131/200000)⟩⟩, ⟨.polynomial 148, [22, 24, 52, 7, 57, 29, 31], ⟨27, true, (4136/15625)⟩⟩, ⟨.polynomial 107, [37, 27, 56, 5, 20, 25, 34], ⟨568, true, (10141/31250)⟩⟩, ⟨.polynomial 149, [38, 12, 57, 18, 21, 51, 37], ⟨39, true, (2279/4000)⟩⟩, ⟨.polynomial 150, [49, 13, 11, 52, 1, 6, 35], ⟨359, true, (482631/1000000)⟩⟩, ⟨.polynomial 134, [62, 27, 21, 10, 3, 54, 37], ⟨126, true, (99223/500000)⟩⟩, ⟨.polynomial 110, [26, 50, 53, 11, 25, 18, 47], ⟨146, true, (238369/1000000)⟩⟩]
def state47 : List Endpoint := [⟨146, true, (238369/1000000)⟩, ⟨126, true, (99223/500000)⟩, ⟨359, true, (482631/1000000)⟩, ⟨39, true, (2279/4000)⟩, ⟨568, true, (10141/31250)⟩, ⟨27, true, (4136/15625)⟩, ⟨356, true, (45131/200000)⟩, ⟨38, true, (33919/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 151, [6, 62, 42, 20, 13, 53, 49], ⟨169, true, (46337/200000)⟩⟩, ⟨.polynomial 115, [16, 56, 22, 35, 58, 0, 41], ⟨689, true, (16041/62500)⟩⟩, ⟨.polynomial 37, [44, 52, 54, 26, 65, 0, 45], ⟨67, true, (38827/200000)⟩⟩, ⟨.polynomial 152, [16, 45, 9], ⟨35, true, (151459/200000)⟩⟩, ⟨.polynomial 153, [53, 67, 14], ⟨37, false, (261707/500000)⟩⟩, ⟨.polynomial 154, [54, 8, 7], ⟨59, true, (233247/1000000)⟩⟩, ⟨.polynomial 40, [19, 3, 36], ⟨37, true, (474271/1000000)⟩⟩, ⟨.polynomial 43, [70, 4, 59], ⟨56, true, (76027/200000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (76027/200000)⟩, ⟨37, true, (474271/1000000)⟩, ⟨59, true, (233247/1000000)⟩, ⟨37, false, (261707/500000)⟩, ⟨35, true, (151459/200000)⟩, ⟨67, true, (38827/200000)⟩, ⟨689, true, (16041/62500)⟩, ⟨169, true, (46337/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨56, true, (76027/200000)⟩, ⟨37, true, (474271/1000000)⟩, ⟨59, true, (233247/1000000)⟩, ⟨37, false, (261707/500000)⟩, ⟨35, true, (151459/200000)⟩, ⟨67, true, (38827/200000)⟩, ⟨146, true, (238369/1000000)⟩, ⟨126, true, (99223/500000)⟩, ⟨568, true, (10141/31250)⟩, ⟨356, true, (45131/200000)⟩, ⟨579, true, (122479/1000000)⟩, ⟨357, true, (1267/6250)⟩, ⟨157, true, (134273/1000000)⟩, ⟨16, true, (92173/500000)⟩, ⟨36, true, (16383/100000)⟩, ⟨578, true, (228129/1000000)⟩, ⟨358, true, (9281/50000)⟩, ⟨138, true, (305039/1000000)⟩, ⟨167, true, (190689/1000000)⟩, ⟨367, true, (58153/500000)⟩, ⟨137, true, (80759/200000)⟩, ⟨679, true, (123659/1000000)⟩, ⟨589, false, (74895760593/125000000000)⟩, ⟨138, false, (224466604657/500000000000)⟩, ⟨135, false, (409567/500000)⟩, ⟨124, false, (379541003605531/502000000000000)⟩, ⟨35, false, (409567/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 8, 9, 12, 14, 16, 18, 19, 20, 21, 22, 25, 29, 37, 38, 39, 41, 51, 52, 53, 55, 57, 58, 59, 60, 63, 64, 65, 67, 68, 69, 71] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 120, [0, 35, 8], ⟨58, true, (797647/1000000)⟩⟩, ⟨.polynomial 44, [14, 36, 29], ⟨18, true, (185173/500000)⟩⟩, ⟨.polynomial 155, [13, 22, 14], ⟨135, true, (185197/250000)⟩⟩, ⟨.polynomial 156, [32, 13, 24], ⟨569, true, (169569/500000)⟩⟩, ⟨.polynomial 60, [2, 27], ⟨13, true, (207823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [31, 14, 5, 19, 31], ⟨356, false, (275169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [32, 17, 42, 7, 32], ⟨57, false, (142143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [33, 18, 43, 8, 2, 31], ⟨137, false, (235991/500000)⟩⟩]
def state49 : List Endpoint := [⟨137, false, (235991/500000)⟩, ⟨57, false, (142143/1000000)⟩, ⟨356, false, (275169/1000000)⟩, ⟨13, true, (207823/1000000)⟩, ⟨569, true, (169569/500000)⟩, ⟨135, true, (185197/250000)⟩, ⟨18, true, (185173/500000)⟩, ⟨58, true, (797647/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [11, 27, 13, 22, 34, 1], ⟨56, false, (212609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [12, 28, 14, 23, 13, 20], ⟨356, true, (231727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [13, 29, 15, 24, 5, 2], ⟨136, false, (145867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 30, 16, 25, 10, 27, 26], ⟨568, true, (334921/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [3, 41, 17, 48, 16, 2], ⟨357, true, (21631/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [4, 42, 18, 49, 8, 37, 2], ⟨137, false, (111819/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [5, 43, 19, 50, 28, 8], ⟨367, false, (118973/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 44, 20, 51, 14, 3], ⟨578, true, (49541/200000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (49541/200000)⟩, ⟨367, false, (118973/1000000)⟩, ⟨137, false, (111819/250000)⟩, ⟨357, true, (21631/100000)⟩, ⟨568, true, (334921/1000000)⟩, ⟨136, false, (145867/1000000)⟩, ⟨356, true, (231727/1000000)⟩, ⟨56, false, (212609/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [7, 45, 21, 52, 18, 12], ⟨579, true, (125187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 23, 24, 50, 51, 49, 34], ⟨368, true, (59541/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 36, 37, 49, 15, 5], ⟨356, true, (59401/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [41, 46, 2, 3, 0, 1, 49], ⟨367, true, (60447/500000)⟩⟩]
def state51 : List Endpoint := [⟨367, true, (60447/500000)⟩, ⟨356, true, (59401/250000)⟩, ⟨368, true, (59541/500000)⟩, ⟨579, true, (125187/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 0) (u := 5) (low := (60447/500000)) (high := (118973/1000000))
    hstate51 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(498021/1000000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(331582803/502000000),true⟩)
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
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpmhl
